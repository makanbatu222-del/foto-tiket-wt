/* Pemindai dokumen sederhana: deteksi tepi kertas, geser sudut, luruskan (perspektif), filter scan.
   Tanpa library luar, jalan offline. Pakai: Scanner.open(imageElement, dataUrl => {...}) */
const Scanner = (() => {
  let src = null, pts = null, mode = "doc", done = null, drag = -1, view = null;
  const $ = id => document.getElementById(id);

  // ---------- util gambar ----------
  function toCanvas(im, max) {
    const w0 = im.naturalWidth || im.width, h0 = im.naturalHeight || im.height;
    const k = Math.min(1, max / Math.max(w0, h0));
    const c = document.createElement("canvas");
    c.width = Math.round(w0 * k); c.height = Math.round(h0 * k);
    c.getContext("2d").drawImage(im, 0, 0, c.width, c.height);
    return c;
  }
  function rotate(c) {
    const r = document.createElement("canvas");
    r.width = c.height; r.height = c.width;
    const x = r.getContext("2d");
    x.translate(r.width, 0); x.rotate(Math.PI / 2); x.drawImage(c, 0, 0);
    return r;
  }

  // ---------- deteksi kertas (kertas terang di atas alas lebih gelap) ----------
  function detect(c) {
    const s = Math.min(1, 360 / Math.max(c.width, c.height));
    const w = Math.max(8, Math.round(c.width * s)), h = Math.max(8, Math.round(c.height * s));
    const t = document.createElement("canvas"); t.width = w; t.height = h;
    const x = t.getContext("2d"); x.drawImage(c, 0, 0, w, h);
    const d = x.getImageData(0, 0, w, h).data, n = w * h, g = new Uint8Array(n), hist = new Array(256).fill(0);
    for (let i = 0; i < n; i++) { const v = (d[i * 4] * 77 + d[i * 4 + 1] * 150 + d[i * 4 + 2] * 29) >> 8; g[i] = v; hist[v]++; }
    // Otsu
    let sum = 0; for (let i = 0; i < 256; i++) sum += i * hist[i];
    let sB = 0, wB = 0, best = 0, th = 128;
    for (let i = 0; i < 256; i++) {
      wB += hist[i]; if (!wB) continue; const wF = n - wB; if (!wF) break;
      sB += i * hist[i]; const mB = sB / wB, mF = (sum - sB) / wF, v = wB * wF * (mB - mF) * (mB - mF);
      if (v > best) { best = v; th = i; }
    }
    // komponen terang terbesar
    const lab = new Int32Array(n).fill(-1), q = new Int32Array(n);
    let bestId = -1, bestSize = 0, id = 0;
    for (let i = 0; i < n; i++) {
      if (g[i] <= th || lab[i] >= 0) continue;
      let qh = 0, qt = 0; q[qt++] = i; lab[i] = id; let size = 0;
      while (qh < qt) {
        const p = q[qh++]; size++; const px = p % w, py = (p / w) | 0;
        if (px > 0 && g[p - 1] > th && lab[p - 1] < 0) { lab[p - 1] = id; q[qt++] = p - 1; }
        if (px < w - 1 && g[p + 1] > th && lab[p + 1] < 0) { lab[p + 1] = id; q[qt++] = p + 1; }
        if (py > 0 && g[p - w] > th && lab[p - w] < 0) { lab[p - w] = id; q[qt++] = p - w; }
        if (py < h - 1 && g[p + w] > th && lab[p + w] < 0) { lab[p + w] = id; q[qt++] = p + w; }
      }
      if (size > bestSize) { bestSize = size; bestId = id; }
      id++;
    }
    const inset = () => [[.06, .06], [.94, .06], [.94, .94], [.06, .94]].map(([a, b]) => [a * c.width, b * c.height]);
    if (bestId < 0 || bestSize < n * 0.12 || bestSize > n * 0.97) return inset();
    let tl = [0, 0, 1e9], tr = [0, 0, -1e9], br = [0, 0, -1e9], bl = [0, 0, 1e9];
    for (let i = 0; i < n; i++) {
      if (lab[i] !== bestId) continue;
      const px = i % w, py = (i / w) | 0, a = px + py, b = px - py;
      if (a < tl[2]) tl = [px, py, a]; if (a > br[2]) br = [px, py, a];
      if (b > tr[2]) tr = [px, py, b]; if (b < bl[2]) bl = [px, py, b];
    }
    return [tl, tr, br, bl].map(p => [(p[0] + .5) / s, (p[1] + .5) / s]);
  }

  // ---------- homografi & luruskan ----------
  function solve(A, b) {
    const n = b.length;
    for (let i = 0; i < n; i++) {
      let m = i; for (let r = i + 1; r < n; r++) if (Math.abs(A[r][i]) > Math.abs(A[m][i])) m = r;
      [A[i], A[m]] = [A[m], A[i]]; [b[i], b[m]] = [b[m], b[i]];
      for (let r = i + 1; r < n; r++) { const f = A[r][i] / A[i][i]; for (let k = i; k < n; k++) A[r][k] -= f * A[i][k]; b[r] -= f * b[i]; }
    }
    const x = new Array(n);
    for (let i = n - 1; i >= 0; i--) { let s = b[i]; for (let k = i + 1; k < n; k++) s -= A[i][k] * x[k]; x[i] = s / A[i][i]; }
    return x;
  }
  function homography(from, to) { // peta titik from -> to
    const A = [], b = [];
    for (let i = 0; i < 4; i++) {
      const [x, y] = from[i], [u, v] = to[i];
      A.push([x, y, 1, 0, 0, 0, -u * x, -u * y]); b.push(u);
      A.push([0, 0, 0, x, y, 1, -v * x, -v * y]); b.push(v);
    }
    return solve(A, b);
  }
  const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
  function warp(c, p, maxSide) {
    let W = Math.max(dist(p[0], p[1]), dist(p[3], p[2])), H = Math.max(dist(p[0], p[3]), dist(p[1], p[2]));
    const k = Math.min(1, maxSide / Math.max(W, H)); W = Math.max(50, Math.round(W * k)); H = Math.max(50, Math.round(H * k));
    const h = homography([[0, 0], [W, 0], [W, H], [0, H]], p);
    const sw = c.width, sh = c.height, sd = c.getContext("2d").getImageData(0, 0, sw, sh).data;
    const o = document.createElement("canvas"); o.width = W; o.height = H;
    const ox = o.getContext("2d"), od = ox.createImageData(W, H), dd = od.data;
    for (let v = 0; v < H; v++) for (let u = 0; u < W; u++) {
      const z = h[6] * u + h[7] * v + 1, x = (h[0] * u + h[1] * v + h[2]) / z, y = (h[3] * u + h[4] * v + h[5]) / z;
      const x0 = Math.min(sw - 2, Math.max(0, x | 0)), y0 = Math.min(sh - 2, Math.max(0, y | 0)), fx = Math.min(1, Math.max(0, x - x0)), fy = Math.min(1, Math.max(0, y - y0));
      const i00 = (y0 * sw + x0) * 4, i10 = i00 + 4, i01 = i00 + sw * 4, i11 = i01 + 4, j = (v * W + u) * 4;
      for (let ch = 0; ch < 3; ch++)
        dd[j + ch] = (sd[i00 + ch] * (1 - fx) + sd[i10 + ch] * fx) * (1 - fy) + (sd[i01 + ch] * (1 - fx) + sd[i11 + ch] * fx) * fy;
      dd[j + 3] = 255;
    }
    ox.putImageData(od, 0, 0);
    return o;
  }

  // ---------- filter scan ----------
  function filter(c, m) {
    if (m === "color") return c;
    const w = c.width, h = c.height, x = c.getContext("2d"), im = x.getImageData(0, 0, w, h), d = im.data, n = w * h;
    const g = new Float32Array(n);
    for (let i = 0; i < n; i++) g[i] = d[i * 4] * .299 + d[i * 4 + 1] * .587 + d[i * 4 + 2] * .114;
    // latar (rata-rata lokal) via integral image -> hilangkan bayangan
    const S = new Float64Array((w + 1) * (h + 1)), r = Math.max(8, Math.round(Math.max(w, h) / 30));
    for (let y = 0; y < h; y++) { let row = 0; for (let xx = 0; xx < w; xx++) { row += g[y * w + xx]; S[(y + 1) * (w + 1) + xx + 1] = S[y * (w + 1) + xx + 1] + row; } }
    for (let y = 0; y < h; y++) {
      const y1 = Math.max(0, y - r), y2 = Math.min(h, y + r + 1);
      for (let xx = 0; xx < w; xx++) {
        const x1 = Math.max(0, xx - r), x2 = Math.min(w, xx + r + 1);
        const bg = (S[y2 * (w + 1) + x2] - S[y1 * (w + 1) + x2] - S[y2 * (w + 1) + x1] + S[y1 * (w + 1) + x1]) / ((x2 - x1) * (y2 - y1));
        let v = g[y * w + xx] / Math.max(bg, 1) * 255; // 255 = kertas
        if (m === "bw") v = v < 215 ? 0 : 255; else { const tt = Math.max(0, Math.min(1, (v - 60) / (240 - 60))); v = 255 * Math.pow(tt, 2.2); }
        const i = (y * w + xx) * 4; d[i] = d[i + 1] = d[i + 2] = v;
      }
    }
    x.putImageData(im, 0, 0);
    return c;
  }

  // ---------- tampilan & sentuhan ----------
  function draw() {
    const cv = $("scCanvas"), box = $("scWrap").getBoundingClientRect();
    const k = Math.min(box.width / src.width, box.height / src.height);
    cv.width = Math.round(src.width * k); cv.height = Math.round(src.height * k);
    view = { k };
    const x = cv.getContext("2d"); x.drawImage(src, 0, 0, cv.width, cv.height);
    const P = pts.map(p => [p[0] * k, p[1] * k]);
    x.fillStyle = "rgba(0,0,0,.45)"; x.beginPath(); x.rect(0, 0, cv.width, cv.height);
    x.moveTo(P[0][0], P[0][1]); for (let i = 3; i >= 0; i--) x.lineTo(P[i][0], P[i][1]); x.closePath(); x.fill("evenodd");
    x.strokeStyle = "#ffc21a"; x.lineWidth = 3; x.beginPath(); P.forEach((p, i) => i ? x.lineTo(p[0], p[1]) : x.moveTo(p[0], p[1])); x.closePath(); x.stroke();
    P.forEach(p => { x.beginPath(); x.arc(p[0], p[1], 14, 0, 7); x.fillStyle = "rgba(255,194,26,.35)"; x.fill(); x.lineWidth = 3; x.stroke(); });
  }
  function pos(e) { const r = $("scCanvas").getBoundingClientRect(); return [(e.clientX - r.left) / view.k, (e.clientY - r.top) / view.k]; }
  function bind() {
    const cv = $("scCanvas");
    cv.addEventListener("pointerdown", e => {
      const p = pos(e); let bi = -1, bd = 40 / view.k;
      pts.forEach((q, i) => { const dd = dist(p, q); if (dd < bd) { bd = dd; bi = i; } });
      if (bi >= 0) { drag = bi; cv.setPointerCapture(e.pointerId); e.preventDefault(); }
    });
    cv.addEventListener("pointermove", e => {
      if (drag < 0) return; const p = pos(e);
      pts[drag] = [Math.max(0, Math.min(src.width, p[0])), Math.max(0, Math.min(src.height, p[1]))]; draw();
    });
    const up = () => drag = -1; cv.addEventListener("pointerup", up); cv.addEventListener("pointercancel", up);
    document.querySelectorAll("#scModes button").forEach(b => b.onclick = () => { mode = b.dataset.m; marks(); });
    $("scRot").onclick = () => { src = rotate(src); pts = detect(src); draw(); };
    $("scAuto").onclick = () => { pts = detect(src); draw(); };
    $("scFull").onclick = () => { pts = [[0, 0], [src.width, 0], [src.width, src.height], [0, src.height]]; draw(); };
    $("scCancel").onclick = close;
    $("scOk").onclick = () => {
      $("scOk").disabled = true; $("scOk").textContent = "Memproses…";
      setTimeout(() => {
        try {
          const out = filter(warp(src, pts, 1400), mode);
          const url = out.toDataURL("image/jpeg", mode === "color" ? .75 : .7);
          const cb = done; close(); cb && cb(url);
        } finally { $("scOk").disabled = false; $("scOk").textContent = "Pakai"; }
      }, 30);
    };
    window.addEventListener("resize", () => { if (!$("scan").classList.contains("hide")) draw(); });
  }
  function marks() { document.querySelectorAll("#scModes button").forEach(b => b.classList.toggle("on", b.dataset.m === mode)); try { localStorage.setItem("t_scanmode", mode) } catch (e) {} }
  function close() { $("scan").classList.add("hide"); document.body.style.overflow = ""; done = null; }
  let bound = false;
  return {
    open(im, cb) {
      if (!bound) { bind(); bound = true; }
      src = toCanvas(im, 2000); pts = detect(src); done = cb;
      try { mode = localStorage.getItem("t_scanmode") || "doc" } catch (e) { mode = "doc" }
      marks();
      $("scan").classList.remove("hide"); document.body.style.overflow = "hidden";
      requestAnimationFrame(draw);
    },
    _test: { detect, warp, filter, homography }
  };
})();
