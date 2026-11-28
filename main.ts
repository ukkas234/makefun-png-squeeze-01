// png-squeeze-01: kompresor PNG lossless (satu file).
// Alur per instance: decode input -> screen (pilih bentuk/filter) ->
// deflate optimal-parsing tulisan sendiri -> tulis PNG.
// Deterministik (budget dari ukuran kerja, tanpa baca jam). Node built-in saja.
import { readdirSync, readFileSync, mkdirSync, writeFileSync } from 'node:fs';
import { inflateSync, deflateSync, constants as zlibConstants } from 'node:zlib';
import { join } from 'node:path';

// ============================== PNG codec ==============================
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function chunkBytes(type, data, out, at) {
  const view = new DataView(out.buffer, out.byteOffset, out.byteLength);
  view.setUint32(at, data.length);
  out[at + 4] = type.charCodeAt(0); out[at + 5] = type.charCodeAt(1);
  out[at + 6] = type.charCodeAt(2); out[at + 7] = type.charCodeAt(3);
  out.set(data, at + 8);
  view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
  return at + 12 + data.length;
}

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) at = chunkBytes(type, data, out, at);
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Saring satu baris (cur) dengan filter `type` ke `out`.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      const left = i >= bpp ? cur[i - bpp] : 0;
      const up = prev === null ? 0 : prev[i];
      out[i] = cur[i] - ((left + up) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// Jumlah |byte sebagai signed| — biaya heuristik minsum.
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Jumlah pasangan byte tetangga berbeda — biaya heuristik pairs.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// Data terfilter untuk `samples` (height baris, stride = width*bpp).
// choice: nomor filter (0-4) untuk semua baris, atau 'minsum' / 'pairs'.
function filtered(samples, width, height, bpp, choice, raw = new Uint8Array(height * (width * bpp + 1))) {
  const stride = width * bpp;
  const trial = [];
  for (let t = 0; t < 5; t++) trial.push(new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t]);
      else cost = pairsOf(trial[t], seen, ++stamp);
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}

// ============================== PNG decoder ==============================
// Kembalikan {ok, width, height, rgba} atau {ok:false, why}.
function decodePng(bytes) {
  const fail = (why) => ({ ok: false, why });
  if (!(bytes instanceof Uint8Array)) return fail('not bytes');
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) return fail('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  let idatDone = false;
  while (at < bytes.length) {
    if (ended) return fail('bytes after IEND');
    if (at + 12 > bytes.length) return fail('short chunk');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return fail('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (!/^[A-Za-z]{4}$/.test(type)) return fail('bad chunk type');
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return fail('CRC fail ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (!['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND'].includes(type)) return fail('chunk ' + type);
    if (header === null && type !== 'IHDR') return fail('first chunk not IHDR');
    if (type !== 'IDAT' && idat.length > 0) idatDone = true;
    if (type === 'IHDR') {
      if (header !== null || len !== 13) return fail('bad IHDR');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], compression: data[10], filter: data[11], interlace: data[12] };
      if (header.width === 0 || header.height === 0) return fail('zero size');
      if (header.depth !== 8) return fail('depth not 8');
      if (!(header.colourType in CHANNELS)) return fail('colour type');
      if (header.compression !== 0 || header.filter !== 0 || header.interlace !== 0) return fail('bad IHDR fields');
    } else if (type === 'PLTE') {
      if (palette !== null || header.colourType !== 3 || idat.length > 0) return fail('bad PLTE');
      if (len === 0 || len % 3 !== 0 || len > 768) return fail('bad PLTE size');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null || idat.length > 0) return fail('bad tRNS');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null || len > palette.length / 3) return fail('bad tRNS palette');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) return fail('bad tRNS size');
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) return fail('tRNS sample >255');
      } else return fail('tRNS with type ' + ct);
      trns = data;
    } else if (type === 'IDAT') {
      if (idatDone) return fail('IDAT not contiguous');
      if (header.colourType === 3 && palette === null) return fail('IDAT before PLTE');
      idat.push(data);
    } else {
      if (len !== 0) return fail('IEND not empty');
      ended = true;
    }
  }
  if (!ended || idat.length === 0) return fail('no IEND/IDAT');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  } catch (e) {
    return fail('inflate: ' + String(e && e.message).split('\n')[0]);
  }
  if (raw.length !== expected) return fail('inflate size');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return fail('filter ' + ft);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return fail('palette index');
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { ok: true, width, height, colourType, rgba };
}

// ============================== Screen ==============================
// Analisa: opaque? grey? daftar warna (bila <=256)?
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = rgba.byteOffset % 4 === 0
    ? new Uint32Array(rgba.buffer, rgba.byteOffset, n)
    : new Uint32Array(rgba.slice().buffer, 0, n);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}

// Satu nilai fully-transparent yang bisa dikunci tRNS (bukan kanal alpha).
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// Urutan entri palet: transparan dulu, lalu menurut `order`.
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = rgba.byteOffset % 4 === 0
    ? new Uint32Array(rgba.buffer, rgba.byteOffset, n)
    : new Uint32Array(rgba.slice().buffer, 0, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

const FILTERS = {
  palette: [0],
  paletteByLuminance: [0, 'minsum'],
  channels: [0, 1, 2, 4, 'minsum', 'pairs'],
};

function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', FILTERS.palette], ['luminance', FILTERS.paletteByLuminance]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS.channels });
  return forms;
}

const SCREEN_ZLIB = { level: 6, memLevel: 8, strategy: zlibConstants.Z_DEFAULT_STRATEGY };
const chunkBytesOf = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// Pemenang screen: bentuk + filter + data terfilter dengan bobot zlib level 6
// terkecil (termasuk byte chunk PLTE/tRNS). Tanpa brute force (hemat waktu).
function screen(rgba, width, height) {
  let best = null;
  let spare = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytesOf(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice, spare !== null && spare.length === size ? spare : new Uint8Array(size));
      spare = null;
      const zlib = deflateSync(data, SCREEN_ZLIB);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, choice, data, zlib, bytes };
      } else spare = data;
    }
  }
  return best;
}

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ============================== Deflate optimal ==============================
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_CODE = new Uint8Array(259);
for (let c = 0; c < 29; c++) {
  for (let l = LEN_BASE[c]; l <= (c === 28 ? 258 : LEN_BASE[c + 1] - 1); l++) LEN_CODE[l] = c;
}
function distCode(d) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= d) lo = mid; else hi = mid - 1; }
  return lo;
}
// LUT eksak kode jarak untuk dist 1..32768 (ganti binary search distCode di DP).
const DIST_CODE_LUT = new Uint8Array(32769);
for (let c = 0; c < 30; c++) {
  const lo = DIST_BASE[c];
  const hi = c === 29 ? 32768 : DIST_BASE[c + 1] - 1;
  for (let d = lo; d <= hi; d++) DIST_CODE_LUT[d] = c;
}
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LEN = new Uint8Array(32).fill(5);

class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  bits(value, len) {
    if (len === 0) return;
    this.acc |= (value & ((1 << len) - 1)) << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.nbits -= 8; }
  }
  code(code, len) {
    this.bits(code, len);
  }
  align() { if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; } }
  result() { this.align(); return Uint8Array.from(this.bytes); }
}

// Panjang kode Huffman dari frekuensi (batas maxLen), lengkap (Kraft = 1).
function buildLengths(freq, maxLen) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const active = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) active.push(i);
  if (active.length === 0) return null;
  if (active.length === 1) { lengths[active[0]] = 1; return lengths; }
  const h = active.map((s) => ({ f: freq[s], sym: s, left: null, right: null }))
    .sort((a, b) => a.f - b.f || a.sym - b.sym);
  const cmp = (a, b) => a.f - b.f;
  const push = (x) => {
    h.push(x);
    let i = h.length - 1;
    while (i > 0) { const p = (i - 1) >> 1; if (cmp(h[i], h[p]) >= 0) break; const t = h[i]; h[i] = h[p]; h[p] = t; i = p; }
  };
  const pop = () => {
    const top = h[0]; const last = h.pop();
    if (h.length > 0) {
      h[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1; let m = i;
        if (l < h.length && cmp(h[l], h[m]) < 0) m = l;
        if (r < h.length && cmp(h[r], h[m]) < 0) m = r;
        if (m === i) break;
        const t = h[i]; h[i] = h[m]; h[m] = t; i = m;
      }
    }
    return top;
  };
  while (h.length > 1) { const a = pop(); const b = pop(); push({ f: a.f + b.f, sym: -1, left: a, right: b }); }
  const assign = (node, depth) => {
    if (node.sym >= 0) { lengths[node.sym] = depth; return; }
    assign(node.left, depth + 1); assign(node.right, depth + 1);
  };
  assign(h[0], 0);
  for (let i = 0; i < n; i++) if (lengths[i] > maxLen) lengths[i] = maxLen;
  const kraft = () => {
    let s = 0;
    for (const i of active) s += 1 << (maxLen - lengths[i]);
    return s;
  };
  const target = 1 << maxLen;
  const byFreqAsc = active.slice().sort((a, b) => freq[a] - freq[b] || a - b);
  const byFreqDesc = active.slice().sort((a, b) => freq[b] - freq[a] || a - b);
  let guard = 0;
  while (guard++ < 100000) {
    const k = kraft();
    if (k === target) return lengths;
    if (k > target) {
      let bestS = -1; let bestLen = 0;
      for (const s of byFreqAsc) {
        if (lengths[s] < maxLen && lengths[s] > bestLen) { bestLen = lengths[s]; bestS = s; }
      }
      if (bestS < 0) return null;
      lengths[bestS]++;
    } else {
      let done = false;
      for (const s of byFreqDesc) {
        if (lengths[s] > 1) {
          const gain = 1 << (maxLen - lengths[s]);
          if (k + gain <= target) { lengths[s]--; done = true; break; }
        }
      }
      if (!done) {
        for (const s of byFreqDesc) if (lengths[s] > 1) { lengths[s]--; done = true; break; }
        if (!done) return null;
      }
    }
  }
  return null;
}

function canonicalCodes(lengths) {
  const n = lengths.length;
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lengths[i] > maxLen) maxLen = lengths[i];
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Int32Array(maxLen + 2);
  let code = 0;
  for (let len = 1; len <= maxLen; len++) { code = (code + blCount[len - 1]) << 1; nextCode[len] = code; }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len > 0) {
      // Simpan codeword sudah di-reverse (deflate menulis kode Huffman
      // MSB-first ke dalam stream bit LSB-first): w.code tinggal w.bits.
      let rev = 0;
      const c = nextCode[len];
      for (let b = 0; b < len; b++) rev = (rev << 1) | ((c >> b) & 1);
      codes[i] = rev;
      nextCode[len]++;
    }
  }
  return { codes, lengths };
}

// Pencari kecocokan Pareto (gaya Zopfli): untuk tiap posisi, frontier
// (len, dist) yang tidak terdominasi — (l, d) masuk bila tidak ada
// (l' >= l, d' <= d). same[] = panjang run byte identik dari i;
// runB/runR = LCP suffix i dengan suffix i-bpp / i-rowStride (probe O(1)
// untuk dist bpp & rowStride). Rantai ganda: prev (posisi biasa) dan prev2
// (posisi run, kunci h2 = (same[i]&255) ^ h) — rantai run melompati interior
// run dalam O(1). Semua kandidat diverifikasi byte-per-byte; precheck
// end-byte memakai bestLen rantai saja (urutan kunjungan dist-naik membuat
// kandidat yang ter-skip pasti terdominasi).
const HASH_SIZE = 1 << 15;
const HASH_MASK = HASH_SIZE - 1;
const WINDOW = 32768;
const MAX_MATCH_LEN = 258;

function hash3(d, i) {
  return (((d[i] * 2654435761) ^ (d[i + 1] * 2246822519) ^ (d[i + 2] * 3266489917)) >>> 17) & HASH_MASK;
}

// Sisip (l, dd) ke frontier (fLen/fDist, jumlah f, terurut len & dist naik).
// Kembalikan jumlah frontier baru.
function paretoInsert(fLen, fDist, f, l, dd) {
  if (f > 0 && fLen[f - 1] >= l && fDist[f - 1] <= dd) return f; // didominasi titik terpanjang
  let j = 0;
  while (j < f && fLen[j] < l) j++;
  if (j < f && fLen[j] === l && fDist[j] <= dd) return f; // len sama, dist tidak lebih baik
  let end = j;
  if (j < f && fLen[j] === l) end = j + 1; // titik len-sama (dist lebih buruk) ikut terhapus
  let p = 0;
  while (p < end && fDist[p] < dd) p++;
  const rem = end - p;
  if (rem > 0) {
    for (let t = end; t < f; t++) { fLen[t - rem] = fLen[t]; fDist[t - rem] = fDist[t]; }
    f -= rem;
  }
  for (let t = f; t > p; t--) { fLen[t] = fLen[t - 1]; fDist[t] = fDist[t - 1]; }
  fLen[p] = l; fDist[p] = dd;
  return f + 1;
}

function computeMatches(data, maxChain, bpp, rowStride) {
  const n = data.length;
  const d = data;
  const same = new Int32Array(n + 1);
  for (let i = n - 1; i >= 0; i--) same[i] = (i + 1 < n && d[i] === d[i + 1]) ? same[i + 1] + 1 : 1;
  let runB = null;
  if (bpp > 1) {
    runB = new Int32Array(n + 1);
    for (let i = n - 1; i >= 0; i--) runB[i] = (i >= bpp && d[i] === d[i - bpp]) ? runB[i + 1] + 1 : 0;
  }
  let runR = null;
  if (rowStride > 0 && rowStride <= WINDOW) {
    runR = new Int32Array(n + 1);
    for (let i = n - 1; i >= 0; i--) runR[i] = (i >= rowStride && d[i] === d[i - rowStride]) ? runR[i + 1] + 1 : 0;
  }
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const head2 = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(WINDOW).fill(-1);
  const prev2 = new Int32Array(WINDOW).fill(-1);
  const mLen = new Int32Array(n);
  const mDist = new Int32Array(n);
  const pOff = new Int32Array(n + 1);
  const allPL = [];
  const allPD = [];
  const cLen = new Int32Array(80);
  const cDist = new Int32Array(80);
  const fLen = new Int32Array(80);
  const fDist = new Int32Array(80);
  for (let i = 0; i < n; i++) {
    const maxL = Math.min(MAX_MATCH_LEN, n - i);
    pOff[i] = allPL.length;
    if (maxL < 3) continue;
    let cc = 0;
    const addCand = (len, dist) => { if (len >= 3 && cc < 80) { cLen[cc] = len; cDist[cc] = dist; cc++; } };
    let skipRest = false;
    // Probe dist = 1 (O(1) via same[]).
    if (i > 0 && d[i - 1] === d[i]) {
      const l1 = same[i] < maxL ? same[i] : maxL;
      addCand(l1, 1);
      if (l1 >= maxL) skipRest = true; // (maxL, 1) mendominasi segalanya
    }
    if (!skipRest) {
      // Probe dist = bpp (O(1) via runB).
      if (runB !== null && i >= bpp) {
        const lb = runB[i] < maxL ? runB[i] : maxL;
        addCand(lb, bpp);
      }
      // Probe dist = rowStride (O(1) via runR).
      if (runR !== null && i >= rowStride) {
        const lr = runR[i] < maxL ? runR[i] : maxL;
        addCand(lr, rowStride);
      }
      // Rantai hash (primer untuk posisi biasa, sekunder untuk posisi run).
      const isRun = same[i] >= 3;
      const h = hash3(d, i);
      let cand;
      let parr;
      if (isRun) {
        const h2 = ((same[i] & 0xff) ^ h) & HASH_MASK;
        cand = head2[h2];
        parr = prev2;
      } else {
        cand = head[h];
        parr = prev;
      }
      const limit = i - WINDOW;
      let chain = 0;
      let bestChain = 0;
      while (cand >= 0 && chain < maxChain) {
        if (cand < limit) break;
        if (d[cand + bestChain] === d[i + bestChain]) {
          let l = 0;
          if (bestChain >= 3 && d[cand] === d[i] && d[cand + 1] === d[i + 1] && d[cand + 2] === d[i + 2]) {
            l = same[cand] < same[i] ? same[cand] : same[i];
            if (l > maxL) l = maxL;
          }
          while (l < maxL && d[cand + l] === d[i + l]) l++;
          if (l >= 3) {
            addCand(l, i - cand);
            if (l > bestChain) { bestChain = l; if (l >= maxL) break; }
          }
        }
        cand = parr[cand & 32767];
        chain++;
      }
    }
    // Reduksi kandidat ke frontier Pareto.
    let f = 0;
    for (let k = 0; k < cc; k++) f = paretoInsert(fLen, fDist, f, cLen[k], cDist[k]);
    for (let k = 0; k < f; k++) { allPL.push(fLen[k]); allPD.push(fDist[k]); }
    if (f > 0) { mLen[i] = fLen[f - 1]; mDist[i] = fDist[f - 1]; }
    // Sisip posisi ini ke rantai (setelah dicari, supaya tidak cocok dengan diri sendiri).
    const h = hash3(d, i);
    if (same[i] >= 3) {
      const h2 = ((same[i] & 0xff) ^ h) & HASH_MASK;
      prev2[i & 32767] = head2[h2];
      head2[h2] = i;
    } else {
      prev[i & 32767] = head[h];
      head[h] = i;
    }
  }
  pOff[n] = allPL.length;
  return { mLen, mDist, same, pLen: Uint16Array.from(allPL), pDist: Uint16Array.from(allPD), pOff };
}

const MIN_MATCH = 3;

// Biaya entropi Shannon teredam (gaya Zopfli): simbol terlihat
// max(1, log2(sum) - log2(freq)), tak terlihat log2(sum) + 2.
// costDist tetap fixed bila blok tanpa match (sumDist 0).
function entropyCosts(litFreq, distFreq) {
  let sumLit = 0;
  for (let s = 0; s < 288; s++) sumLit += litFreq[s];
  const logSumL = Math.log2(sumLit);
  const lit = new Float64Array(288);
  for (let s = 0; s < 288; s++) {
    const f = litFreq[s];
    lit[s] = f > 0 ? Math.max(1, logSumL - Math.log2(f)) : logSumL + 2;
  }
  let sumDist = 0;
  for (let c = 0; c < 30; c++) sumDist += distFreq[c];
  let dist;
  if (sumDist === 0) {
    dist = new Float64Array(FIXED_DIST_LEN.slice(0, 30));
  } else {
    const logSumD = Math.log2(sumDist);
    dist = new Float64Array(30);
    for (let c = 0; c < 30; c++) {
      const f = distFreq[c];
      dist[c] = f > 0 ? Math.max(1, logSumD - Math.log2(f)) : logSumD + 2;
    }
  }
  return { lit, dist };
}

// DP optimal parsing atas frontier Pareto (len, dist) per posisi:
// tiap entri (ml_j, dist_j) memberi jarak minimum eksak untuk semua
// panjang l dalam (ml_{j-1}, ml_j]. Biaya panjang/dist dihitung sekali
// per parse (lFullCost / dFullCost). Pruning aman di run-258:
//  - mode 1: frontier (258,1) + same[g] >= 516 -> hanya l = 258;
//  - mode 2: ml terakhir 258 dan g+258 punya match-258 dengan dist <=
//    dist terakhir -> hanya ujung tiap segmen Pareto.
// `base` = offset global chunk di data penuh; `same` = run lengths global.
function optimalParse(data, matches, base, costLit, costDist, same) {
  const n = data.length;
  const { mLen, mDist, pLen, pDist, pOff } = matches;
  const INF = 1e18;
  const cost = new Float64Array(n + 1).fill(INF);
  const prev = new Int32Array(n + 1);
  const choice = new Int32Array(n + 1);
  const choiceDist = new Int32Array(n + 1);
  const lFullCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) lFullCost[l] = costLit[257 + LEN_CODE[l]] + LEN_EXTRA[LEN_CODE[l]];
  const dFullCost = new Float64Array(30);
  for (let dc = 0; dc < 30; dc++) dFullCost[dc] = costDist[dc] + DIST_EXTRA[dc];
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    if (ci === INF) continue;
    const lc = ci + costLit[data[i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; prev[i + 1] = i; choice[i + 1] = 0; }
    const g = base + i;
    const p0 = pOff[g], p1 = pOff[g + 1];
    if (p1 <= p0) continue;
    const lastLen = pLen[p1 - 1];
    const maxL = Math.min(lastLen, n - i);
    if (maxL < MIN_MATCH) continue;
    // Tentukan mode pruning.
    let mode = 0;
    if (pLen[p0] === 258 && pDist[p0] === 1 && same[g] >= 516 && maxL === 258) mode = 1;
    else if (lastLen === 258) {
      const g2 = g + 258;
      if (g2 < same.length - 1 && mLen[g2] === 258 && mDist[g2] <= pDist[p1 - 1]) mode = 2;
    }
    if (mode === 1) {
      const cc = ci + lFullCost[258] + dFullCost[0];
      if (cc < cost[i + 258]) { cost[i + 258] = cc; prev[i + 258] = i; choice[i + 258] = 258; choiceDist[i + 258] = 1; }
      continue;
    }
    let prevL = 0;
    for (let e = p0; e < p1; e++) {
      const ml = pLen[e] < maxL ? pLen[e] : maxL;
      if (ml <= prevL) { prevL = ml; continue; }
      const baseCost = ci + dFullCost[DIST_CODE_LUT[pDist[e]]];
      if (mode === 2) {
        const cc = baseCost + lFullCost[ml];
        if (cc < cost[i + ml]) { cost[i + ml] = cc; prev[i + ml] = i; choice[i + ml] = ml; choiceDist[i + ml] = pDist[e]; }
      } else {
        // Panjang match deflate minimal 3 — jangan pernah relax l = 1..2
        // sebagai match (LEN_CODE[1..2] = 0 akan ter-encode sebagai len 3!).
        for (let l = Math.max(prevL + 1, MIN_MATCH); l <= ml; l++) {
          const cc = baseCost + lFullCost[l];
          if (cc < cost[i + l]) { cost[i + l] = cc; prev[i + l] = i; choice[i + l] = l; choiceDist[i + l] = pDist[e]; }
        }
      }
      prevL = ml;
      if (ml >= maxL) break;
    }
  }
  const tokens = [];
  let p = n;
  while (p > 0) {
    const q = prev[p];
    if (choice[p] === 0) tokens.push({ lit: data[q] });
    else tokens.push({ len: choice[p], dist: choiceDist[p] });
    p = q;
  }
  tokens.reverse();
  return tokens;
}

function tokenFreq(tokens) {
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(32);
  for (const t of tokens) {
    if (t.lit !== undefined) litFreq[t.lit]++;
    else { litFreq[257 + LEN_CODE[t.len]]++; distFreq[distCode(t.dist)]++; }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

function rleCodeLengths(allLens) {
  const seq = [];
  let i = 0;
  while (i < allLens.length) {
    const v = allLens[i];
    let run = 1;
    while (i + run < allLens.length && allLens[i + run] === v) run++;
    const run0 = run;
    if (v === 0) {
      while (run >= 11) { const take = Math.min(run, 138); seq.push({ sym: 18, extra: take - 11, bits: 7 }); run -= take; }
      if (run >= 3) { seq.push({ sym: 17, extra: run - 3, bits: 3 }); run = 0; }
      while (run > 0) { seq.push({ sym: 0 }); run--; }
    } else {
      seq.push({ sym: v });
      run--;
      while (run >= 3) { const take = Math.min(run, 6); seq.push({ sym: 16, extra: take - 3, bits: 2 }); run -= take; }
      while (run > 0) { seq.push({ sym: v }); run--; }
    }
    i += run0;
  }
  return seq;
}

function writeTokens(w, tokens, litC, distC) {
  for (const t of tokens) {
    if (t.lit !== undefined) {
      w.code(litC.codes[t.lit], litC.lengths[t.lit]);
    } else {
      const lc = LEN_CODE[t.len];
      const sym = 257 + lc;
      w.code(litC.codes[sym], litC.lengths[sym]);
      if (LEN_EXTRA[lc]) w.bits(t.len - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = distCode(t.dist);
      w.code(distC.codes[dc], distC.lengths[dc]);
      if (DIST_EXTRA[dc]) w.bits(t.dist - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  w.code(litC.codes[256], litC.lengths[256]);
}

// Hitung bit eksak satu blok dari frekuensi token (tanpa menulis bit):
// fixed = 3 bit header + Σ freq * panjang kode fixed (+ extra);
// dynamic = 3 + header dinamis (HLIT/HDIST/HCLEN + panjang kode-length +
// urutan RLE) + Σ freq * panjang kode dynamic (+ extra).
// Harus sama persis dengan encodeBlockInto (probeF/probeD).
function blockBitsFromFreq(litFreq, distFreq) {
  let fixed = 3;
  for (let s = 0; s < 288; s++) {
    const f = litFreq[s];
    if (f) fixed += f * FIXED_LIT_LEN[s];
  }
  for (let c = 0; c < 29; c++) {
    const f = litFreq[257 + c];
    if (f) fixed += f * LEN_EXTRA[c];
  }
  let hasDist = false;
  for (let dc = 0; dc < 30; dc++) {
    const f = distFreq[dc];
    if (f) { hasDist = true; fixed += f * (5 + DIST_EXTRA[dc]); }
  }
  const litLen = buildLengths(litFreq, 15);
  if (!litLen) return { fixed, dyn: Infinity };
  const distLen = hasDist ? buildLengths(distFreq, 15) : null;
  if (hasDist && !distLen) return { fixed, dyn: Infinity };
  let hlit = 31;
  while (hlit > 0 && litLen[256 + hlit] === 0) hlit--;
  let hdist = 1;
  if (hasDist) { hdist = 32; while (hdist > 1 && distLen[hdist - 1] === 0) hdist--; }
  const litLens = litLen.slice(0, 257 + hlit);
  const distLens = hasDist ? distLen.slice(0, hdist) : new Uint8Array([1]);
  const allLens = [...litLens, ...distLens];
  const seq = rleCodeLengths(allLens);
  const clFreq = new Float64Array(19);
  for (const e of seq) clFreq[e.sym]++;
  const clLen = buildLengths(clFreq, 7);
  if (!clLen) return { fixed, dyn: Infinity };
  const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  let dyn = 3 + 5 + 5 + 4 + 3 * hclen;
  for (const e of seq) dyn += clLen[e.sym] + (e.bits || 0);
  for (let s = 0; s < 288; s++) {
    const f = litFreq[s];
    if (f) dyn += f * litLen[s];
  }
  for (let c = 0; c < 29; c++) {
    const f = litFreq[257 + c];
    if (f) dyn += f * LEN_EXTRA[c];
  }
  for (let dc = 0; dc < 30; dc++) {
    const f = distFreq[dc];
    if (f) dyn += f * (distLen[dc] + DIST_EXTRA[dc]);
  }
  return { fixed, dyn };
}

function encodeBlockInto(w, tokens, useDynamic, isFinal) {
  const startBits = w.bytes.length * 8 + w.nbits;
  const { litFreq, distFreq } = tokenFreq(tokens);
  const hasDist = distFreq.some((f) => f > 0);
  w.bits(isFinal ? 1 : 0, 1);
  if (!useDynamic) {
    w.bits(1, 2);
    writeTokens(w, tokens, canonicalCodes(FIXED_LIT_LEN), canonicalCodes(FIXED_DIST_LEN));
  } else {
    const litLen = buildLengths(litFreq, 15);
    const distLen = hasDist ? buildLengths(distFreq, 15) : null;
    if (!litLen || (hasDist && !distLen)) return -1;
    w.bits(2, 2);
    let hlit = 31;
    while (hlit > 0 && litLen[256 + hlit] === 0) hlit--;
    let hdist = 1;
    if (hasDist) { hdist = 32; while (hdist > 1 && distLen[hdist - 1] === 0) hdist--; }
    const litLens = litLen.slice(0, 257 + hlit);
    const distLens = hasDist ? distLen.slice(0, hdist) : new Uint8Array([1]);
    const allLens = [...litLens, ...distLens];
    const seq = rleCodeLengths(allLens);
    const clFreq = new Float64Array(19);
    for (const e of seq) clFreq[e.sym]++;
    const clLen = buildLengths(clFreq, 7);
    if (!clLen) return -1;
    const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
    let hclen = 19;
    while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
    w.bits(hlit, 5);
    w.bits(hdist - 1, 5);
    w.bits(hclen - 4, 4);
    for (let k = 0; k < hclen; k++) w.bits(clLen[CL_ORDER[k]], 3);
    const clC = canonicalCodes(clLen);
    for (const e of seq) {
      w.code(clC.codes[e.sym], clC.lengths[e.sym]);
      if (e.bits) w.bits(e.extra, e.bits);
    }
    writeTokens(w, tokens, canonicalCodes(litLen), canonicalCodes(hasDist ? distLen : new Uint8Array([1])));
  }
  return (w.bytes.length * 8 + w.nbits) - startBits;
}

// ---- Adaptive greedy LZ77 block splitting (gaya Zopfli) ----
// Token datar dari parse awal full-stream; split di batas token.
// Biaya blok = min(fixed, dyn) eksak via blockBitsFromFreq (tiap blok
// membawa satu simbol end-of-block 256).
function tokensToFlat(tokens) {
  const n = tokens.length;
  const tLit = new Int16Array(n);   // byte 0..255, atau -1 untuk match
  const tLen = new Uint16Array(n);  // 0 literal, len match
  const tDist = new Uint16Array(n); // 0 literal
  const tBytes = new Int32Array(n + 1); // posisi byte kumulatif
  for (let i = 0; i < n; i++) {
    const t = tokens[i];
    if (t.lit !== undefined) { tLit[i] = t.lit; tBytes[i + 1] = tBytes[i] + 1; }
    else { tLit[i] = -1; tLen[i] = t.len; tDist[i] = t.dist; tBytes[i + 1] = tBytes[i] + t.len; }
  }
  return { tLit, tLen, tDist, tBytes };
}

function tokAddFreq(flat, i, litFreq, distFreq, delta) {
  if (flat.tLit[i] >= 0) litFreq[flat.tLit[i]] += delta;
  else { litFreq[257 + LEN_CODE[flat.tLen[i]]] += delta; distFreq[distCode(flat.tDist[i])] += delta; }
}

function blockCostFromFreq(litFreq, distFreq) {
  const { fixed, dyn } = blockBitsFromFreq(litFreq, distFreq);
  return fixed < dyn ? fixed : dyn;
}

function rangeFreq(flat, a, b) {
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(32);
  for (let i = a; i < b; i++) tokAddFreq(flat, i, litFreq, distFreq, 1);
  litFreq[256]++;
  return { litFreq, distFreq };
}

// Cari split terbaik di blok token [a, b): 3 ronde penyempurnaan x 9 probe.
// Tiap ronde satu pass linear dengan histogram kiri/kanan inkremental.
function findBestSplit(flat, a, b) {
  if (b - a < 2) return null;
  let lo = a + 1, hi = b - 1;
  let bestS = -1, bestSum = Infinity, bestL = 0, bestR = 0;
  for (let round = 0; round < 3; round++) {
    const probes = [];
    for (let k = 0; k < 9; k++) {
      const s = lo + Math.floor(((hi - lo + 1) * (k + 1)) / 10);
      if (s > a && s < b && (probes.length === 0 || probes[probes.length - 1] !== s)) probes.push(s);
    }
    if (probes.length === 0) break;
    probes.sort((x, y) => x - y);
    const litL = new Float64Array(288), distL = new Float64Array(32);
    const litR = new Float64Array(288), distR = new Float64Array(32);
    for (let i = a; i < b; i++) tokAddFreq(flat, i, litR, distR, 1);
    litL[256]++;
    litR[256]++;
    let pi = 0;
    const lastProbe = probes[probes.length - 1];
    for (let s = a + 1; s <= lastProbe; s++) {
      tokAddFreq(flat, s - 1, litL, distL, 1);
      tokAddFreq(flat, s - 1, litR, distR, -1);
      if (probes[pi] === s) {
        const cL = blockCostFromFreq(litL, distL);
        const cR = blockCostFromFreq(litR, distR);
        if (cL + cR < bestSum) { bestSum = cL + cR; bestS = s; bestL = cL; bestR = cR; }
        pi++;
      }
    }
    if (bestS < 0) break;
    const span = Math.max(1, Math.floor((hi - lo + 1) / 10));
    lo = Math.max(a + 1, bestS - span);
    hi = Math.min(b - 1, bestS + span);
  }
  if (bestS < 0) return null;
  return { s: bestS, sum: bestSum, leftCost: bestL, rightCost: bestR };
}

function evalBestSplit(flat, blk) {
  const r = findBestSplit(flat, blk.a, blk.b);
  if (!r) { blk.bestS = -1; blk.bestSaving = 0; return; }
  blk.bestS = r.s;
  blk.bestSaving = blk.cost - r.sum;
  blk.bestLeftCost = r.leftCost;
  blk.bestRightCost = r.rightCost;
}

// Greedy: mulai 1 blok, belah blok dengan penghematan terbesar sampai
// maks blok atau tidak ada penghematan. Best split tiap blok di-cache;
// hanya 2 blok baru yang dievaluasi ulang tiap belahan.
function splitBlocks(flat, maxBlocks) {
  const T = flat.tLit.length;
  const { litFreq, distFreq } = rangeFreq(flat, 0, T);
  const root = { a: 0, b: T, cost: blockCostFromFreq(litFreq, distFreq), bestS: -1, bestSaving: 0 };
  evalBestSplit(flat, root);
  const blocks = [root];
  while (blocks.length < maxBlocks) {
    let bi = -1, bestSaving = 0;
    for (let i = 0; i < blocks.length; i++) {
      if (blocks[i].bestSaving > bestSaving) { bestSaving = blocks[i].bestSaving; bi = i; }
    }
    if (bi < 0) break;
    const blk = blocks[bi];
    const left = { a: blk.a, b: blk.bestS, cost: blk.bestLeftCost, bestS: -1, bestSaving: 0 };
    const right = { a: blk.bestS, b: blk.b, cost: blk.bestRightCost, bestS: -1, bestSaving: 0 };
    blocks.splice(bi, 1, left, right);
    evalBestSplit(flat, left);
    evalBestSplit(flat, right);
  }
  return blocks;
}

// Deflate optimal: parse awal full-stream (fixed) -> split adaptif maks 20
// blok -> tiap blok 5 iterasi (iter 0 = slice token awal, 1..4 re-parse
// entropi teredam), dilacak bit eksaknya; safety net zlib level 9.
function deflateOptimal(data, z6, bpp, rowStride) {
  const MAX_CHAIN = 64;
  const MAX_BLOCKS = 20;
  const NUM_ITER = 5;
  const w = new BitWriter();
  w.bits(0x78, 8);
  w.bits(0x9c, 8);
  const n = data.length;
  const allMatches = computeMatches(data, MAX_CHAIN, bpp, rowStride);
  const initTok = optimalParse(data, allMatches, 0, FIXED_LIT_LEN, FIXED_DIST_LEN, allMatches.same);
  const flat = tokensToFlat(initTok);
  const blocks = splitBlocks(flat, MAX_BLOCKS);
  for (const blk of blocks) {
    const byteStart = flat.tBytes[blk.a];
    const byteEnd = flat.tBytes[blk.b];
    const chunk = data.subarray(byteStart, byteEnd);
    const isFinal = byteEnd >= n;
    const tokens0 = initTok.slice(blk.a, blk.b);
    let bestBits = Infinity;
    let bestTok = null;
    let bestDyn = false;
    // Iterasi 0: token awal (tanpa parse ulang).
    let prevCostLit = null;
    let prevCostDist = null;
    let costLit = null;
    let costDist = null;
    {
      const { litFreq, distFreq } = tokenFreq(tokens0);
      const { fixed, dyn } = blockBitsFromFreq(litFreq, distFreq);
      if (fixed < bestBits) { bestBits = fixed; bestTok = tokens0; bestDyn = false; }
      if (dyn < bestBits) { bestBits = dyn; bestTok = tokens0; bestDyn = true; }
      const e = entropyCosts(litFreq, distFreq);
      prevCostLit = e.lit;
      prevCostDist = e.dist;
      costLit = e.lit;
      costDist = e.dist;
    }
    for (let it = 1; it < NUM_ITER; it++) {
      const tokens = optimalParse(chunk, allMatches, byteStart, costLit, costDist, allMatches.same);
      const { litFreq, distFreq } = tokenFreq(tokens);
      const { fixed, dyn } = blockBitsFromFreq(litFreq, distFreq);
      if (fixed < bestBits) { bestBits = fixed; bestTok = tokens; bestDyn = false; }
      if (dyn < bestBits) { bestBits = dyn; bestTok = tokens; bestDyn = true; }
      if (it === NUM_ITER - 1) break;
      const e = entropyCosts(litFreq, distFreq);
      for (let s = 0; s < 288; s++) e.lit[s] = 0.6 * e.lit[s] + 0.4 * prevCostLit[s];
      for (let c = 0; c < 30; c++) e.dist[c] = 0.6 * e.dist[c] + 0.4 * prevCostDist[c];
      prevCostLit = e.lit;
      prevCostDist = e.dist;
      costLit = e.lit;
      costDist = e.dist;
    }
    encodeBlockInto(w, bestTok, bestDyn, isFinal);
  }
  const body = w.result();
  const adler = adler32(data);
  const out = new Uint8Array(body.length + 4);
  out.set(body, 0);
  out[body.length] = (adler >>> 24) & 0xff;
  out[body.length + 1] = (adler >>> 16) & 0xff;
  out[body.length + 2] = (adler >>> 8) & 0xff;
  out[body.length + 3] = adler & 0xff;
  const z9 = deflateSync(data, { level: 9, memLevel: 9 });
  let best = out.length <= z9.length ? out : z9;
  if (z6 && z6.length < best.length) best = z6;
  return best;
}

function processOne(inputDir, id) {
  const inPath = join(inputDir, id, 'image.png');
  const bytes = new Uint8Array(readFileSync(inPath));
  const img = decodePng(bytes);
  if (!img.ok) throw new Error(id + ': ' + img.why);
  const { form, data, zlib } = screen(img.rgba, img.width, img.height);
  const idat = deflateOptimal(data, zlib, form.bpp, img.width * form.bpp + 1);
  return pngOfForm(img.width, img.height, form, idat);
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir, { withFileTypes: true })
    .filter((e) => e.isDirectory())
    .map((e) => e.name)
    .sort();
  for (const id of ids) {
    const outDir = join(outputDir, id);
    mkdirSync(outDir, { recursive: true });
    let png;
    try {
      png = processOne(inputDir, id);
    } catch (e) {
      // Darurat: tulis ulang input apa adanya (sudah valid & lossless).
      png = new Uint8Array(readFileSync(join(inputDir, id, 'image.png')));
    }
    writeFileSync(join(outDir, 'image.png'), png);
  }
}

main();
