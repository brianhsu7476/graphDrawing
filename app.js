'use strict';

const NS = 'http://www.w3.org/2000/svg';
const STORAGE_KEY = 'graphDrawing.state';
const FORMAT = 'graph-drawing';
const FORMAT_VERSION = 2;

const svg = document.getElementById('canvas');
const world = document.getElementById('world');
const input = document.getElementById('input');
const statusEl = document.getElementById('status');

const STYLE = {
  font: '14px system-ui, sans-serif',
  nodeFill: '#ffffff',
  nodeStroke: '#0969da',
  nodeStrokeWidth: 2,
  dragFill: '#ddf4ff',
  edgeStroke: '#57606a',
  edgeWidth: 2,
  textFill: '#1f2328',
  weightFill: '#bc4c00',
  minRadius: 18,
  dotRadius: 7,        // node size when names are hidden
  dotFill: '#0969da',
  dotDragFill: '#54aeff',
  coloredEdgeWidth: 3,
};

// is a #rrggbb colour dark enough to need white text on it?
function isDark(hex) {
  const v = parseInt(hex.slice(1), 16);
  const r = (v >> 16) & 255, g = (v >> 8) & 255, b = v & 255;
  return 0.299 * r + 0.587 * g + 0.114 * b < 150;
}

// ---------- state ----------
// nodes: string[]; edges: {a, b, w}[]  (w = weight label or null; duplicates kept = multi-edges)
let graph = parseGraph('', false);
let directed = false;
let showLabels = true;   // false = draw nodes as small dots without names
// how automatic layout works: 'force' (spring layout), 'scc' (directed: SCC rings in DAG layers),
// 'bct' (block-cut tree, 圓方樹). The structured ones lay out the whole graph whenever its
// shape changes; layouts.js has the algorithms.
let layoutMode = 'force';
let structureSig = '';   // nodes + edges the current structured layout was computed for
const pos = new Map();                   // name -> {x, y} in world coords
let view = { cx: 0, cy: 0, s: 1 };       // world point shown at screen center, and zoom
let simHandle = null;
let drag = null;

// ---------- parsing ----------
// The language itself lives in graphlang.js (parseGraph). Directed mode matters for
// operations such as products and complements, so it is passed along.
function parse(text) {
  return parseGraph(text, directed);
}

// Would this name be misread if written without quotes?
function needsQuote(n) {
  return n === '' || /[\s,;:\->[\]()|=#]/.test(n) || n.includes('..')
    || n === 'Petersen' || graph.defNames.has(n);
}
const quote = (n) => `"${n}"`;
const nameText = (n) => (needsQuote(n) ? quote(n) : n);

// Write a token back as text, keeping the style it was typed in.
function tokenText(parts, w, short, sep, quoted = false) {
  if (parts.length === 1) {
    const n = parts[0];
    // a bare 2-character token would mean an edge, so it gets quotes too
    return needsQuote(n) || [...n].length === 2 ? quote(n) : n;
  }
  let body;
  if (quoted) {
    // a"abc" style: neighbours must not both be bare, or they would merge into one name
    body = parts.map((p, i) => (i === 0 && !needsQuote(p) ? p : quote(p))).join('');
  } else if (short && parts.length === 2 && parts.every((p) => [...p].length === 1 && !needsQuote(p))) {
    body = parts.join('');
  } else {
    body = parts.map(nameText).join(sep);
  }
  return w !== null && w !== '' ? `${body}:${w}` : body;
}

// Replace token spans in the text, right to left so earlier offsets stay valid.
function replaceSpans(text, reps) {
  reps.sort((x, y) => y.start - x.start);
  for (const r of reps) text = text.slice(0, r.start) + r.text + text.slice(r.end);
  return text;
}

// ---------- geometry ----------
const measureCtx = document.createElement('canvas').getContext('2d');
const radiusCache = new Map();
function radius(name) {
  if (!showLabels) return STYLE.dotRadius;
  if (!radiusCache.has(name)) {
    measureCtx.font = STYLE.font;
    const w = measureCtx.measureText(name).width;
    radiusCache.set(name, Math.max(STYLE.minRadius, w / 2 + 9));
  }
  return radiusCache.get(name);
}

function svgSize() {
  const r = svg.getBoundingClientRect();
  return { w: r.width, h: r.height, left: r.left, top: r.top };
}

function screenTransform() {
  const { w, h } = svgSize();
  return { tx: w / 2 - view.cx * view.s, ty: h / 2 - view.cy * view.s };
}

function clientToWorld(clientX, clientY) {
  const { left, top } = svgSize();
  const { tx, ty } = screenTransform();
  return { x: (clientX - left - tx) / view.s, y: (clientY - top - ty) / view.s };
}

function bbox() {
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const n of graph.nodes) {
    const p = pos.get(n), r = radius(n);
    x0 = Math.min(x0, p.x - r); y0 = Math.min(y0, p.y - r);
    x1 = Math.max(x1, p.x + r); y1 = Math.max(y1, p.y + r);
  }
  // leave room for self-loops and curved parallel edges
  const extra = graph.edges.length ? 60 : 0;
  return { x0: x0 - extra, y0: y0 - extra, x1: x1 + extra, y1: y1 + extra };
}

// ---------- rendering ----------
function el(tag, attrs) {
  const e = document.createElementNS(NS, tag);
  for (const k in attrs) e.setAttribute(k, attrs[k]);
  return e;
}

const LOOP_SIZE = 42;      // how far a self-loop reaches out from its node
const PARALLEL_GAP = 36;   // spacing between parallel edges

function unit(dx, dy) {
  const d = Math.hypot(dx, dy) || 1;
  return { x: dx / d, y: dy / d };
}

// For every edge, how much to bend it (parallel edges) or which way a self-loop points.
function edgeLayout() {
  const groups = new Map();
  graph.edges.forEach((e, i) => {
    const key = e.a === e.b ? 'L\u0000' + e.a
      : e.a < e.b ? e.a + '\u0000' + e.b : e.b + '\u0000' + e.a;
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(i);
  });
  const info = new Array(graph.edges.length);
  for (const idx of groups.values()) {
    const k = idx.length;
    const first = graph.edges[idx[0]];
    if (first.a === first.b) {
      const angles = loopAngles(first.a, k);
      idx.forEach((ei, j) => { info[ei] = { angle: angles[j] }; });
    } else {
      idx.forEach((ei, j) => { info[ei] = { offset: (j - (k - 1) / 2) * PARALLEL_GAP }; });
    }
  }
  return info;
}

// Spread k self-loops of node n evenly inside the widest gap between its other edges.
function loopAngles(n, k) {
  const p = pos.get(n);
  const dirs = [];
  for (const { a, b } of graph.edges) {
    if (a === b) continue;
    const other = a === n ? b : b === n ? a : null;
    if (other === null) continue;
    const q = pos.get(other);
    dirs.push(Math.atan2(q.y - p.y, q.x - p.x));
  }
  if (!dirs.length) {
    return Array.from({ length: k }, (_, j) => -Math.PI / 2 + (j * 2 * Math.PI) / k);
  }
  dirs.sort((x, y) => x - y);
  let bestStart = dirs[dirs.length - 1], bestGap = dirs[0] + 2 * Math.PI - bestStart;
  for (let i = 1; i < dirs.length; i++) {
    const gap = dirs[i] - dirs[i - 1];
    if (gap > bestGap) { bestGap = gap; bestStart = dirs[i - 1]; }
  }
  return Array.from({ length: k }, (_, j) => bestStart + (bestGap * (j + 1)) / (k + 1));
}

// Path data + label anchor for one edge.
function edgeGeometry(e, info) {
  const p = pos.get(e.a), q = pos.get(e.b);
  const rp = radius(e.a), rq = radius(e.b) + STYLE.nodeStrokeWidth / 2;

  if (e.a === e.b) {
    const t = info.angle, spread = 0.45, far = rp + LOOP_SIZE;
    const dir = (a, r) => ({ x: p.x + Math.cos(a) * r, y: p.y + Math.sin(a) * r });
    const s = dir(t - spread, rp), en = dir(t + spread, rq);
    const c1 = dir(t - spread * 2, far * 1.25), c2 = dir(t + spread * 2, far * 1.25);
    // label just outside the loop's tip (cubic Bézier at t = 0.5)
    const tipX = (s.x + 3 * c1.x + 3 * c2.x + en.x) / 8, tipY = (s.y + 3 * c1.y + 3 * c2.y + en.y) / 8;
    const label = { x: tipX + Math.cos(t) * 10, y: tipY + Math.sin(t) * 10 };
    return {
      d: `M${s.x} ${s.y} C${c1.x} ${c1.y} ${c2.x} ${c2.y} ${en.x} ${en.y}`,
      lx: label.x, ly: label.y,
      end: en, dir: unit(en.x - c2.x, en.y - c2.y),
    };
  }

  // bend relative to a canonical direction so a->b and b->a curve to opposite sides
  const [lo, hi] = e.a < e.b ? [p, q] : [q, p];
  const n = unit(-(hi.y - lo.y), hi.x - lo.x);
  const mx = (p.x + q.x) / 2, my = (p.y + q.y) / 2;
  const cx = mx + n.x * info.offset * 2, cy = my + n.y * info.offset * 2;
  const us = unit(cx - p.x, cy - p.y), ue = unit(cx - q.x, cy - q.y);
  const sx = p.x + us.x * rp, sy = p.y + us.y * rp;
  const ex = q.x + ue.x * rq, ey = q.y + ue.y * rq;
  const d = info.offset === 0
    ? `M${sx} ${sy} L${ex} ${ey}`
    : `M${sx} ${sy} Q${cx} ${cy} ${ex} ${ey}`;
  // label at the point on the curve at t = 0.5; arrow follows the tangent at the end
  return {
    d,
    lx: 0.25 * sx + 0.5 * cx + 0.25 * ex, ly: 0.25 * sy + 0.5 * cy + 0.25 * ey,
    end: { x: ex, y: ey },
    dir: info.offset === 0 ? unit(ex - sx, ey - sy) : unit(ex - cx, ey - cy),
  };
}

const FONT_FAMILY = 'system-ui, -apple-system, Roboto, Helvetica, Arial, sans-serif';

// Text centred on (x, y). The baseline is shifted by hand (≈0.35em puts the middle of
// digits and lowercase letters on y) instead of using dominant-baseline, which many
// SVG viewers ignore. The white halo is a separate copy behind the text instead of
// paint-order, which many viewers also ignore (they'd paint the halo over the text).
function centeredText(x, y, str, size, fill, halo) {
  const common = {
    x, y: y + size * 0.35, 'text-anchor': 'middle',
    'font-family': FONT_FAMILY, 'font-size': size,
  };
  const t = el('text', { ...common, fill });
  t.textContent = str;
  if (!halo) return t;
  const g = el('g', {});
  const h = el('text', { ...common, fill: '#ffffff', stroke: '#ffffff', 'stroke-width': 4, 'stroke-linejoin': 'round' });
  h.textContent = str;
  g.appendChild(h);
  g.appendChild(t);
  return g;
}

// Arrowhead as a plain triangle with its tip at `tip`, pointing along `dir`.
function arrowHead(tip, dir, interactive, color = STYLE.edgeStroke) {
  const L = 11, W = 5;
  const bx = tip.x - dir.x * L, by = tip.y - dir.y * L;
  const nx = -dir.y * W, ny = dir.x * W;
  const attrs = { points: `${tip.x},${tip.y} ${bx + nx},${by + ny} ${bx - nx},${by - ny}`, fill: color };
  if (interactive) attrs.class = 'edge-arrow';
  return el('polygon', attrs);
}

// interactive = on-screen (adds click targets); false for SVG export
function buildScene(interactive = true) {
  // Only basic SVG is used here (no markers, dominant-baseline or paint-order) so the
  // exported file looks the same in every viewer, not just in browsers.
  const frag = document.createDocumentFragment();

  const edgeLayer = el('g', {});
  const labelLayer = el('g', {});
  const nodeLayer = el('g', {});

  const info = edgeLayout();
  graph.edges.forEach((e, i) => {
    const geo = edgeGeometry(e, info[i]);
    const attrs = {
      d: geo.d, fill: 'none', stroke: e.color || STYLE.edgeStroke,
      'stroke-width': e.color ? STYLE.coloredEdgeWidth : STYLE.edgeWidth, 'stroke-linecap': 'round',
    };
    const g = el('g', interactive ? { 'data-edge': i } : {});
    g.appendChild(el('path', interactive ? { ...attrs, class: 'edge-line' } : attrs));
    if (directed) g.appendChild(arrowHead(geo.end, geo.dir, interactive, e.color || STYLE.edgeStroke));
    // wide invisible stroke so thin edges are easy to click
    if (interactive) g.appendChild(el('path', { d: geo.d, fill: 'none', stroke: 'transparent', 'stroke-width': 14 }));
    edgeLayer.appendChild(g);

    if (e.w !== null) {
      const t = centeredText(geo.lx, geo.ly, e.w, 13, STYLE.weightFill, true);
      if (interactive) t.setAttribute('data-edge', i);
      labelLayer.appendChild(t);
    }
  });

  for (const n of graph.nodes) {
    const p = pos.get(n);
    const g = el('g', interactive ? { 'data-node': n } : {});
    const dragging = drag && drag.type === 'node' && drag.name === n;
    const color = graph.nodeColors.get(n) || null;
    // block nodes of bct(...) are squares; everything else a circle
    const square = graph.nodeShapes && graph.nodeShapes.get(n) === 'square';
    const shape = (attrs) => {
      if (!square) return el('circle', attrs);
      const { cx, cy, r, ...rest } = attrs;
      const h = r * 0.9;   // a square looks bigger than a circle of the same radius
      return el('rect', { x: cx - h, y: cy - h, width: 2 * h, height: 2 * h, rx: 3, ...rest });
    };
    if (showLabels) {
      g.appendChild(shape({
        cx: p.x, cy: p.y, r: radius(n),
        fill: color || (dragging ? STYLE.dragFill : STYLE.nodeFill),
        stroke: color && color !== '#ffffff' ? color : STYLE.nodeStroke, 'stroke-width': STYLE.nodeStrokeWidth,
        ...(color && interactive ? { class: 'colored' } : {}),
      }));
      g.appendChild(centeredText(p.x, p.y, n, 14, color && isDark(color) ? '#ffffff' : STYLE.textFill, false));
    } else {
      const dot = { cx: p.x, cy: p.y, r: radius(n), fill: color || (dragging ? STYLE.dotDragFill : STYLE.dotFill) };
      if (interactive) {
        dot.class = 'dot';
        // the name on hover, and a larger invisible target so small dots are easy to grab
        const title = el('title', {});
        title.textContent = n;
        g.appendChild(title);
        g.appendChild(el('circle', { cx: p.x, cy: p.y, r: 12, fill: 'transparent', class: 'hit' }));
      }
      g.appendChild(shape(dot));
    }
    nodeLayer.appendChild(g);
  }

  frag.appendChild(edgeLayer);
  frag.appendChild(nodeLayer);
  frag.appendChild(labelLayer);
  return frag;
}

function render() {
  const { tx, ty } = screenTransform();
  world.setAttribute('transform', `translate(${tx} ${ty}) scale(${view.s})`);
  world.replaceChildren(buildScene());
  showStatus();
  updateUndoButtons();
}

let layoutNote = '';   // what the current structured layout found (second status line)
function showStatus() {
  const count = `${graph.nodes.length} 個節點，${graph.edges.length} 條邊` + (layoutNote ? `\n${layoutNote}` : '');
  const errs = graph.errors;
  statusEl.classList.toggle('error', errs.length > 0);
  if (!errs.length) { statusEl.textContent = count; statusEl.title = ''; return; }
  const more = errs.length > 1 ? `（還有 ${errs.length - 1} 個錯誤）` : '';
  statusEl.textContent = `⚠ 第 ${errs[0].line} 行：${errs[0].msg}${more}\n${count}`;
  statusEl.title = errs.map((e) => `第 ${e.line} 行：${e.msg}`).join('\n');
}

// A message that stays until the next change (render() would overwrite a plain status).
function info(msg) {
  statusEl.classList.remove('error');
  statusEl.textContent = msg;
}

function notify(msg) {
  statusEl.classList.add('error');
  statusEl.textContent = msg;
}

// Centre and zoom so the whole graph fits. animate = glide there instead of jumping
// (used after the nodes have moved by themselves, e.g. at the end of an auto layout).
let viewAnim = null;   // requestAnimationFrame handle of a running glide
const FIT_MS = 350;
function fitTarget() {
  if (!graph.nodes.length) return { cx: 0, cy: 0, s: 1 };
  const { w, h } = svgSize();
  const b = bbox(), pad = 40;
  const bw = b.x1 - b.x0 + 2 * pad, bh = b.y1 - b.y0 + 2 * pad;
  return { cx: (b.x0 + b.x1) / 2, cy: (b.y0 + b.y1) / 2, s: Math.min(w / bw, h / bh, 2) };
}
function cancelViewAnim() {
  if (viewAnim !== null) { cancelAnimationFrame(viewAnim); viewAnim = null; save(); }
}
function fitView(animate = false) {
  cancelViewAnim();
  const to = fitTarget();
  if (!animate) { view = to; render(); return; }
  const from = { ...view }, t0 = performance.now();
  const frame = () => {
    const t = Math.min(1, (performance.now() - t0) / FIT_MS);
    const k = 1 - Math.pow(1 - t, 3);   // ease-out
    // zoom is interpolated in log space so it feels even whether zooming in or out
    view = {
      cx: from.cx + (to.cx - from.cx) * k,
      cy: from.cy + (to.cy - from.cy) * k,
      s: Math.exp(Math.log(from.s) + (Math.log(to.s) - Math.log(from.s)) * k),
    };
    render();
    if (t < 1) viewAnim = requestAnimationFrame(frame);
    else { viewAnim = null; view = to; render(); save(); }
  };
  viewAnim = requestAnimationFrame(frame);
}

// ---------- force-directed layout (Fruchterman–Reingold) ----------
let simJob = null;   // { movable, fitAfter } of the layout currently animating

function stopLayout() {
  if (simHandle !== null) { cancelAnimationFrame(simHandle); simHandle = null; }
  simJob = null;
}

/**
 * Animate a force layout.
 * @param {Set<string>|null} movable  nodes allowed to move (null = all)
 * @param {object} opts { iterations, fitAfter }
 */
function runLayout(movable = null, { iterations = 300, fitAfter = false } = {}) {
  if (layoutMode !== 'force') { structuredLayout(); return; }
  // If a layout is still running, merge it in so its nodes aren't left half-placed.
  if (simHandle !== null && simJob) {
    movable = movable === null || simJob.movable === null
      ? null : new Set([...simJob.movable, ...movable]);
    fitAfter = fitAfter || simJob.fitAfter;
    iterations = Math.max(iterations, 300);
  }
  stopLayout();
  if (!graph.nodes.length) { render(); return; }
  simJob = { movable, fitAfter };

  const k = 110;           // ideal edge length
  const gravity = 0.5;
  let i = 0;

  const step = () => {
    // Re-read the graph every frame: the text may change (or a node be renamed) mid-animation.
    const names = graph.nodes;
    if (!names.length) { simHandle = null; simJob = null; render(); return; }
    movable = simJob.movable;
    const pairs = new Map();
    for (const { a, b } of graph.edges) {
      if (a !== b) pairs.set(a < b ? a + '\u0000' + b : b + '\u0000' + a, [a, b]);
    }
    for (let rep = 0; rep < 4 && i < iterations; rep++, i++) {
      const temp = Math.max(1, k * (1 - i / iterations));
      const disp = new Map(names.map((n) => [n, { x: 0, y: 0 }]));

      // repulsion between every pair
      for (let a = 0; a < names.length; a++) {
        for (let b = a + 1; b < names.length; b++) {
          const p = pos.get(names[a]), q = pos.get(names[b]);
          let dx = p.x - q.x, dy = p.y - q.y;
          let d = Math.hypot(dx, dy);
          if (d < 0.01) { dx = Math.random() - 0.5; dy = Math.random() - 0.5; d = Math.hypot(dx, dy); }
          const f = (k * k) / d;
          const da = disp.get(names[a]), db = disp.get(names[b]);
          da.x += (dx / d) * f; da.y += (dy / d) * f;
          db.x -= (dx / d) * f; db.y -= (dy / d) * f;
        }
      }

      // attraction along edges (each connected pair counts once, even with parallel edges)
      for (const [a, b] of pairs.values()) {
        const p = pos.get(a), q = pos.get(b);
        const dx = p.x - q.x, dy = p.y - q.y;
        const d = Math.max(0.01, Math.hypot(dx, dy));
        const f = (d * d) / k;
        const da = disp.get(a), db = disp.get(b);
        da.x -= (dx / d) * f; da.y -= (dy / d) * f;
        db.x += (dx / d) * f; db.y += (dy / d) * f;
      }

      // gravity toward the centroid keeps disconnected parts together
      let cx = 0, cy = 0;
      for (const n of names) { cx += pos.get(n).x; cy += pos.get(n).y; }
      cx /= names.length; cy /= names.length;

      for (const n of names) {
        if (movable && !movable.has(n)) continue;
        if (drag && drag.type === 'node' && drag.name === n) continue;
        const p = pos.get(n), dv = disp.get(n);
        // quadratic pull: weak near the centre (doesn't squash clusters),
        // strong far away (isolated nodes don't drift off)
        const gd = Math.hypot(p.x - cx, p.y - cy);
        dv.x -= (p.x - cx) * gd * gravity / k;
        dv.y -= (p.y - cy) * gd * gravity / k;
        const len = Math.hypot(dv.x, dv.y);
        if (len > 0) {
          const m = Math.min(len, temp);
          p.x += (dv.x / len) * m;
          p.y += (dv.y / len) * m;
        }
      }
    }
    render();
    if (i < iterations) {
      simHandle = requestAnimationFrame(step);
    } else {
      simHandle = null;
      simJob = null;
      fitView(true);   // the nodes moved by themselves: bring the whole graph back into view
      save();
      commitHistory();
    }
  };
  simHandle = requestAnimationFrame(step);
}

const structureKey = () => `${directed}|${graph.nodes.join('\u0001')}|${graph.edges.map((e) => e.a + '\u0000' + e.b).join('\u0001')}`;

// what a structured layout found, shown in the status line so the switch visibly does something
function layoutSummary() {
  if (layoutMode === 'scc' && directed) {
    const comps = stronglyConnected(graph.nodes, graph.edges);
    const big = comps.filter((c) => c.length > 1).length;
    return `SCC＋DAG：${comps.length} 個強連通分量（${big} 個超過一個點）`;
  }
  const blocks = biconnectedBlocks(graph.nodes, graph.edges);
  const count = new Map();
  for (const B of blocks) for (const v of B) count.set(v, (count.get(v) || 0) + 1);
  const cuts = [...count.values()].filter((c) => c > 1).length;
  const one = blocks.length === 1 ? '（整張圖是一個 block，所以就是一圈）' : '';
  return `圓方樹：${blocks.length} 個 block、${cuts} 個割點${one}`;
}

// SCC + DAG or block-cut tree for the whole graph; nodes glide to their places, then the view fits.
const STRUCT_MS = 500;
function structuredLayout() {
  stopLayout();
  if (!graph.nodes.length) { render(); return; }
  const target = layoutMode === 'scc' && directed
    ? sccLayout(graph.nodes, graph.edges)
    : blockCutLayout(graph.nodes, graph.edges);
  structureSig = structureKey();
  layoutNote = layoutSummary();
  // centre the new drawing where the graph is now, so the glide is short
  const have = graph.nodes.filter((n) => pos.has(n));
  const cx = have.length ? have.reduce((t, n) => t + pos.get(n).x, 0) / have.length : view.cx;
  const cy = have.length ? have.reduce((t, n) => t + pos.get(n).y, 0) / have.length : view.cy;
  const ts = [...target.values()];
  const tx = (Math.min(...ts.map((p) => p.x)) + Math.max(...ts.map((p) => p.x))) / 2;
  const ty = (Math.min(...ts.map((p) => p.y)) + Math.max(...ts.map((p) => p.y))) / 2;
  for (const p of ts) { p.x += cx - tx; p.y += cy - ty; }
  for (const n of graph.nodes) if (!pos.has(n)) pos.set(n, { x: cx, y: cy });   // new nodes grow out of the middle
  const from = new Map(graph.nodes.map((n) => [n, { ...pos.get(n) }]));
  simJob = { movable: null, fitAfter: true };
  const t0 = performance.now();
  const step = () => {
    const t = Math.min(1, (performance.now() - t0) / STRUCT_MS);
    const k = 1 - Math.pow(1 - t, 3);
    for (const n of graph.nodes) {
      const a = from.get(n), b = target.get(n);
      if (!a || !b || !pos.has(n)) continue;
      if (drag && drag.type === 'node' && drag.name === n) continue;
      pos.set(n, { x: a.x + (b.x - a.x) * k, y: a.y + (b.y - a.y) * k });
    }
    render();
    if (t < 1) { simHandle = requestAnimationFrame(step); return; }
    simHandle = null;
    simJob = null;
    fitView(true);
    save();
    commitHistory();
  };
  simHandle = requestAnimationFrame(step);
}

// Give positions to nodes that don't have one yet: near their placed neighbours.
function placeNewNodes(newNodes) {
  const adj = new Map(graph.nodes.map((n) => [n, []]));
  for (const { a, b } of graph.edges) { adj.get(a).push(b); adj.get(b).push(a); }

  let cx = view.cx, cy = view.cy;
  const placed = graph.nodes.filter((n) => pos.has(n));
  if (placed.length) {
    cx = placed.reduce((s, n) => s + pos.get(n).x, 0) / placed.length;
    cy = placed.reduce((s, n) => s + pos.get(n).y, 0) / placed.length;
  }

  for (const n of newNodes) {
    const nb = adj.get(n).filter((m) => pos.has(m));
    let x = cx, y = cy, spread = 150;
    if (nb.length) {
      x = nb.reduce((s, m) => s + pos.get(m).x, 0) / nb.length;
      y = nb.reduce((s, m) => s + pos.get(m).y, 0) / nb.length;
      spread = 60;
    }
    const ang = Math.random() * Math.PI * 2;
    pos.set(n, { x: x + Math.cos(ang) * spread, y: y + Math.sin(ang) * spread });
  }
}

// ---------- text -> graph ----------
// Each node's neighbours, as a comparable string.
function neighbourKeys(g) {
  const nb = new Map(g.nodes.map((n) => [n, []]));
  for (const { a, b } of g.edges) { if (a === b) continue; nb.get(a).push(b); nb.get(b).push(a); }
  return new Map([...nb].map(([n, l]) => [n, l.sort().join('\u0000')]));
}
const REWIRE_SHARE = 0.5;   // this share of the nodes rewired at once counts as a new drawing

// rewired = true after 🎲 重抽: every node whose neighbours changed is placed again from scratch.
// Without it, the same happens when a text change rewires at least half the nodes (e.g. a new seed
// typed by hand); smaller edits keep the drawing and only nudge the new nodes in.
function applyText(rewired = false) {
  appliedText = input.value;
  const prev = graph;
  const next = parse(input.value);
  const nextSet = new Set(next.nodes);

  for (const n of [...pos.keys()]) if (!nextSet.has(n)) pos.delete(n);
  graph = next;

  // nodes kept by name whose neighbours are now different: their old spots no longer mean anything
  // (e.g. the squares B_1, B_2, ... of bct(...) after a new random graph)
  if (layoutMode === 'force') {
    const before = neighbourKeys(prev), after = neighbourKeys(graph);
    const changed = graph.nodes.filter((n) => pos.has(n) && before.has(n) && before.get(n) !== after.get(n));
    if (changed.length && (rewired || changed.length >= Math.max(3, REWIRE_SHARE * graph.nodes.length))) {
      for (const n of changed) pos.delete(n);
    }
  }

  const fresh = graph.nodes.filter((n) => !pos.has(n));
  if (layoutMode !== 'force') {
    // structured layouts redo the whole drawing when nodes or edges change (not for colours etc.)
    if (fresh.length || structureKey() !== structureSig) structuredLayout();
    else { render(); save(); commitHistory(); }
    return;
  }
  if (!fresh.length) { render(); save(); commitHistory(); return; }

  const keptAny = fresh.length < graph.nodes.length;
  const pinned = placeHinted(fresh);       // e.g. Petersen in its classic shape; the layout leaves these alone
  const rest = fresh.filter((n) => !pinned.has(n));
  placeNewNodes(rest);
  if (rest.length) {
    // many nodes placed again: give the layout as long as a new graph gets
    const many = rest.length >= REWIRE_SHARE * graph.nodes.length;
    runLayout(new Set(rest), keptAny && !many ? { iterations: 150 } : { iterations: 300, fitAfter: true });
  } else {
    fitView(keptAny);   // glide if there was a view to keep, else jump
    save();
    commitHistory();
  }
}

const HINT_RADIUS = 150;   // px, outer radius of a hinted drawing
const HINT_GAP = 80;

// Place new nodes that come with a suggested drawing (parseGraph's hints), one group next to
// another, to the right of what is already on the canvas. Returns the names placed.
function placeHinted(fresh) {
  const placed = new Set();
  if (!graph.hints.size) return placed;
  const freshSet = new Set(fresh);
  const groups = new Map();
  for (const [n, h] of graph.hints) {
    if (!groups.has(h.group)) groups.set(h.group, []);
    groups.get(h.group).push(n);
  }
  const existing = graph.nodes.filter((n) => pos.has(n));
  let right = null;        // x where the next group may start
  let cy = view.cy;
  if (existing.length) {
    right = Math.max(...existing.map((n) => pos.get(n).x + radius(n))) + HINT_GAP;
    cy = existing.reduce((s, n) => s + pos.get(n).y, 0) / existing.length;
  }
  for (const names of groups.values()) {
    if (!names.every((n) => freshSet.has(n) && !placed.has(n))) continue;   // keep what is already drawn
    const R = HINT_RADIUS * (graph.hints.get(names[0]).scale || 1);
    const cx = right === null ? view.cx : right + R;
    for (const n of names) {
      const h = graph.hints.get(n);
      pos.set(n, { x: cx + h.x * R, y: cy + h.y * R });
      placed.add(n);
    }
    right = cx + R + HINT_GAP;
  }
  return placed;
}

// ---------- persistence / import / export ----------
function snapshot() {
  const nodes = {};
  for (const n of graph.nodes) { const p = pos.get(n); nodes[n] = { x: p.x, y: p.y }; }
  return {
    format: FORMAT,
    version: FORMAT_VERSION,
    directed,
    labels: showLabels,
    layout: layoutMode,
    text: input.value,
    nodes,
    view: { ...view },
  };
}

function loadSnapshot(data) {
  if (!data || data.format !== FORMAT || typeof data.text !== 'string') {
    throw new Error('不是有效的 graph-drawing JSON 檔');
  }
  stopLayout();
  setDirected(data.directed === true);
  setLabels(data.labels !== false);   // files from before this option show names
  setLayoutMode(['force', 'scc', 'bct'].includes(data.layout) ? data.layout : 'force');
  input.value = data.text;
  appliedText = data.text;
  graph = parse(data.text);
  pos.clear();
  const nodes = data.nodes || {};
  for (const n of graph.nodes) {
    const p = nodes[n];
    if (p && Number.isFinite(p.x) && Number.isFinite(p.y)) pos.set(n, { x: p.x, y: p.y });
  }
  if (data.view && [data.view.cx, data.view.cy, data.view.s].every(Number.isFinite) && data.view.s > 0) {
    view = { cx: data.view.cx, cy: data.view.cy, s: data.view.s };
  }
  structureSig = structureKey();   // the saved positions are the drawing; don't redo it
  layoutNote = layoutMode === 'force' ? '' : layoutSummary();
  const missing = graph.nodes.filter((n) => !pos.has(n));
  if (missing.length) {
    placeNewNodes(missing);
    runLayout(new Set(missing), { iterations: 150 });
  } else {
    render();
    commitHistory();
  }
  save();
}

// ---------- undo / redo ----------
// undoStack[index] is the last settled state. A change in progress (typing not yet applied,
// a layout still animating) is "dirty": undo first cancels it by going back to undoStack[index].
const HISTORY_LIMIT = 200;
const undoStack = [];
let historyIndex = -1;
let appliedText = '';   // the text the current graph was built from

function captureState() {
  return {
    text: appliedText,
    directed,
    labels: showLabels,
    nodes: graph.nodes.map((n) => [n, pos.get(n).x, pos.get(n).y]),
  };
}
const stateKey = (st) => JSON.stringify(st);

function commitHistory() {
  if (simHandle !== null) return;   // a layout is animating; it records the step when it finishes
  const st = captureState();
  if (historyIndex >= 0 && stateKey(st) === stateKey(undoStack[historyIndex])) { updateUndoButtons(); return; }
  undoStack.splice(historyIndex + 1);          // a new change drops the redo branch
  undoStack.push(st);
  if (undoStack.length > HISTORY_LIMIT) undoStack.shift();
  historyIndex = undoStack.length - 1;
  updateUndoButtons();
}

function isDirty() {
  if (historyIndex < 0) return false;
  return inputTimer !== null || simHandle !== null || input.value !== appliedText
    || stateKey(captureState()) !== stateKey(undoStack[historyIndex]);
}

function restoreState(st) {
  if (editing) closeEditor();
  stopLayout();
  clearTimeout(inputTimer);
  inputTimer = null;
  // keep the caret roughly where it was if the user is in the textarea
  const caret = Math.min(input.selectionStart, st.text.length);
  setDirected(st.directed);
  setLabels(st.labels !== false);
  input.value = st.text;
  if (document.activeElement === input) input.setSelectionRange(caret, caret);
  appliedText = st.text;
  graph = parse(st.text);
  pos.clear();
  for (const [n, x, y] of st.nodes) pos.set(n, { x, y });
  const missing = graph.nodes.filter((n) => !pos.has(n));
  if (missing.length) placeNewNodes(missing);   // shouldn't happen; just in case
  structureSig = structureKey();   // undo brings back the drawing as it was
  layoutNote = layoutMode === 'force' ? '' : layoutSummary();
  render();
  save();
}

function undo() {
  if (drag || historyIndex < 0) return;
  if (isDirty()) restoreState(undoStack[historyIndex]);
  else if (historyIndex > 0) restoreState(undoStack[--historyIndex]);
  updateUndoButtons();
}

function redo() {
  if (drag || historyIndex < 0 || isDirty() || historyIndex >= undoStack.length - 1) return;
  restoreState(undoStack[++historyIndex]);
  updateUndoButtons();
}

const undoBtn = document.getElementById('btn-undo');
const redoBtn = document.getElementById('btn-redo');
function updateUndoButtons() {
  undoBtn.disabled = !(historyIndex > 0 || inputTimer !== null || simHandle !== null);
  redoBtn.disabled = !(historyIndex < undoStack.length - 1);
}

let saveTimer = null;
function save() {
  clearTimeout(saveTimer);
  saveTimer = setTimeout(() => {
    try { localStorage.setItem(STORAGE_KEY, JSON.stringify(snapshot())); } catch (_) { /* ignore */ }
  }, 150);
}

function download(filename, content, type) {
  const url = URL.createObjectURL(new Blob([content], { type }));
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

// Same JSON as 匯出 JSON, onto the clipboard instead of into a file.
async function copyJSON() {
  const text = JSON.stringify(snapshot(), null, 2);
  try {
    await navigator.clipboard.writeText(text);
  } catch (_) {
    // older browsers / no clipboard permission: copy through a hidden text box
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.style.cssText = 'position:fixed;top:0;left:0;opacity:0;';
    document.body.appendChild(ta);
    ta.select();
    const ok = document.execCommand('copy');
    ta.remove();
    if (!ok) { notify('複製失敗，請改用「匯出 JSON」'); return; }
  }
  info('已複製 JSON。之後點一下畫布再按 Ctrl+V 就能貼上匯入');
}

// Ctrl+V of a graph-drawing JSON anywhere except the text boxes imports it.
document.addEventListener('paste', (e) => {
  if (e.target === input || e.target === editor) return;   // normal pasting there
  const text = e.clipboardData && e.clipboardData.getData('text');
  if (!text) return;
  let data;
  try { data = JSON.parse(text); } catch (_) { return; }
  if (!data || data.format !== FORMAT) return;
  e.preventDefault();
  try {
    loadSnapshot(data);
    info('已從剪貼簿匯入');
  } catch (err) {
    notify('匯入失敗：' + err.message);
  }
});

function exportJSON() {
  download('graph.json', JSON.stringify(snapshot(), null, 2), 'application/json');
}

function exportSVG() {
  if (!graph.nodes.length) return;
  download('graph.svg', svgString(), 'image/svg+xml');
}

// PNG = the exported SVG drawn onto a canvas, so both files always look the same.
const PNG_SCALE = 2;          // 2x pixels so it stays sharp on high-DPI screens and in slides
const PNG_MAX_SIDE = 8192;    // stay well under browser canvas limits for huge graphs

function exportPNG() {
  if (!graph.nodes.length) return;
  const b = bbox(), pad = 20;
  const w = b.x1 - b.x0 + 2 * pad, h = b.y1 - b.y0 + 2 * pad;
  const scale = Math.min(PNG_SCALE, PNG_MAX_SIDE / Math.max(w, h));
  const svgText = svgString();

  const img = new Image();
  img.onload = () => {
    const canvas = document.createElement('canvas');
    canvas.width = Math.max(1, Math.round(w * scale));
    canvas.height = Math.max(1, Math.round(h * scale));
    const ctx = canvas.getContext('2d');
    ctx.drawImage(img, 0, 0, canvas.width, canvas.height);
    canvas.toBlob((blob) => {
      if (blob) download('graph.png', blob, 'image/png');
      else statusEl.textContent = '匯出 PNG 失敗';
    }, 'image/png');
  };
  img.onerror = () => { statusEl.textContent = '匯出 PNG 失敗'; };
  img.src = 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(svgText);
}

function svgString() {
  const b = bbox(), pad = 20;
  const w = b.x1 - b.x0 + 2 * pad, h = b.y1 - b.y0 + 2 * pad;
  const out = el('svg', {
    xmlns: NS, width: Math.ceil(w), height: Math.ceil(h),
    viewBox: `${b.x0 - pad} ${b.y0 - pad} ${w} ${h}`,
  });
  out.appendChild(el('rect', { x: b.x0 - pad, y: b.y0 - pad, width: w, height: h, fill: '#ffffff' }));
  out.appendChild(buildScene(false));
  return '<?xml version="1.0" encoding="UTF-8"?>\n' + new XMLSerializer().serializeToString(out);
}

function importFile(file) {
  const reader = new FileReader();
  reader.onload = () => {
    try { loadSnapshot(JSON.parse(reader.result)); }
    catch (err) { statusEl.textContent = '匯入失敗：' + err.message; }
  };
  reader.readAsText(file);
}

// ---------- editing from the canvas (rewrites the text, which stays the source of truth) ----------
const editor = document.getElementById('editor');
let editing = null;   // { commit(value) -> error message or null }

// Apply text typed in the last 250 ms now, so the graph matches the textarea. Returns true if it did.
function flushInput() {
  if (inputTimer === null) return false;
  clearTimeout(inputTimer);
  inputTimer = null;
  applyText();
  return true;
}

function openEditor(wx, wy, value, placeholder, commit) {
  const { tx, ty } = screenTransform();
  editor.hidden = false;   // visible first, so its size can be measured
  // centred on the node/edge, but kept fully inside the canvas (matters on narrow phone screens)
  const { w, h } = svgSize();
  const hw = editor.offsetWidth / 2 + 4, hh = editor.offsetHeight / 2 + 4;
  const clamp = (v, lo, hi) => (lo > hi ? (lo + hi) / 2 : Math.min(hi, Math.max(lo, v)));
  editor.style.left = `${clamp(wx * view.s + tx, hw, w - hw)}px`;
  editor.style.top = `${clamp(wy * view.s + ty, hh, h - hh)}px`;
  editor.value = value;
  editor.placeholder = placeholder;
  editor.title = '';
  editor.classList.remove('invalid');
  editor.hidden = false;
  editing = { commit };
  editor.focus();
  editor.select();
}

function closeEditor() {
  editing = null;
  editor.hidden = true;
}

// Returns true when the edit was applied (or there was nothing to apply).
function commitEditor() {
  if (!editing) return true;
  const err = editing.commit(editor.value.trim());
  if (err) {
    editor.classList.add('invalid');
    editor.title = err;
    statusEl.textContent = err;
    return false;
  }
  closeEditor();
  return true;
}

editor.addEventListener('keydown', (e) => {
  if (e.isComposing) return;   // let the IME finish (e.g. 注音 / 倉頡 input)
  if (e.key === 'Enter') { e.preventDefault(); commitEditor(); }
  else if (e.key === 'Escape') { e.preventDefault(); closeEditor(); render(); }
});
editor.addEventListener('blur', () => {
  // clicking elsewhere: apply if valid, otherwise discard (the error stays in the status line)
  if (editing && !commitEditor()) {
    const msg = statusEl.textContent;
    closeEditor();
    render();
    statusEl.textContent = msg;
  }
});

// Any name works now: names that would be misread are written back with quotes.
function validateName(v) {
  if (!v) return '名稱不能是空的';
  if (v.includes('"')) return '名稱不能包含引號 "';
  return null;
}

function editNode(name) {
  if (graph.generated.has(name)) {
    notify(`「${name}」是由範圍、定義或運算產生的節點，請直接改左邊的文字`);
    return;
  }
  const p = pos.get(name);
  openEditor(p.x, p.y, name, '節點名稱', (v) => {
    if (v === name) return null;
    const err = validateName(v);
    if (err) return err;
    if (graph.nodes.includes(v)) return `節點「${v}」已經存在`;
    renameNode(name, v);
    return null;
  });
}

function editEdge(i) {
  const e = graph.edges[i];
  const geo = edgeGeometry(e, edgeLayout()[i]);
  openEditor(geo.lx, geo.ly, e.w ?? '', '權重（留空＝無）', (v) => {
    if (/[\s,;#()[\]"]/.test(v)) return '權重不能包含空白或 , ; # ( ) [ ] "';
    setEdgeWeight(i, v === '' ? null : v);
    return null;
  });
}

function renameNode(oldName, newName) {
  const { tokens, spans } = parse(input.value);
  const reps = [];
  // directly typed tokens such as  ab  a-b:3  [xy]
  for (const tk of tokens) {
    if (!tk.parts.includes(oldName)) continue;
    const parts = tk.parts.map((p) => (p === oldName ? newName : p));
    reps.push({ start: tk.start, end: tk.end, text: tokenText(parts, tk.w, tk.short, tk.sep, tk.quoted) });
  }
  // names typed as arguments, e.g. the a in K(a,b,c) or G(a,b)
  for (const sp of spans.get(oldName) || []) reps.push({ start: sp.start, end: sp.end, text: nameText(newName) });
  // the node keeps its position under the new name
  pos.set(newName, pos.get(oldName));
  pos.delete(oldName);
  if (simJob && simJob.movable && simJob.movable.delete(oldName)) simJob.movable.add(newName);
  input.value = replaceSpans(input.value, reps);
  applyText();
}

// A typed edge (ab:5) gets its weight written into its own token. An edge made by K(...),
// a definition, an operation, ... has no token, so its weight goes into a weight(...) line.
function setEdgeWeight(i, w) {
  const before = input.value;
  const e0 = parse(before).edges[i];
  const key = edgeKeyOf(e0.a, e0.b);
  const own = (it) => it.kind === 'edge' && it.keys.length === 1 && it.keys[0] === key;
  const rebuild = (c, rest) => `weight(${rest.map((it) => it.text).join(' ')})`;
  let text;
  if (e0.tok === null) {
    const item = tokenText([e0.a, e0.b], null, true, '-') + ':' + (w ?? '');
    const weightOf = (g) => { const f = g.edges.find((x) => edgeKeyOf(x.a, x.b) === key); return f ? f.w : null; };
    text = setModifier(before, {
      callsOf: (g) => g.weightCalls, own, rebuild,
      isRight: (g) => weightOf(g) === w,
      candidate: () => true,
      addText: (c) => (c.items.length ? ' ' : '') + item,
      newLine: `weight(${item})`,
    });
  } else {
    // drop weight(...) items that would hide the token's own weight, then edit the token
    text = setModifier(before, { callsOf: (g) => g.weightCalls, own, rebuild, isRight: () => true });
    text = setTokenWeight(text, i, w);
  }
  if (text === before) return;
  input.value = text;
  applyText();
}
function setTokenWeight(source, i, w) {
  const g = parse(source);
  const e = g.edges[i];
  if (e.w === w) return source;
  const tk = g.tokens[e.tok];
  let text;
  if (tk.parts.length === 2) {
    text = tokenText(tk.parts, w, tk.short, tk.sep, tk.quoted);
  } else {
    // a path like a-b-c:4 shares one weight; split it so only this link changes
    text = tk.parts.slice(0, -1)
      .map((p, j) => tokenText([p, tk.parts[j + 1]], j === e.seg ? w : tk.w, false, tk.sep))
      .join(' ');
  }
  return replaceSpans(source, [{ start: tk.start, end: tk.end, text }]);
}

// ---------- interaction ----------
// ---------- paint mode ----------
// Colours live in the text as color(c, items...) lines (see graphlang.js). Painting rewrites them:
// the clicked edge/node is first taken out of every color(...) that names exactly it, then, if it
// doesn't already come out in the wanted colour (e.g. from color(red, K(1..6))), it is added to
// the last color(...) of that colour, or to a new color(...) line at the end.
const PAINT_COLORS = ['red', 'blue', 'green', 'orange', 'purple', 'yellow', 'teal', 'black'];
let painting = false;
let paintColor = 'red';   // colour text written into color(...): a name, '#rrggbb' or 'none'

const edgeKeyOf = (a, b) => (directed || a < b ? a + '\u0000' + b : b + '\u0000' + a);

function paintEdge(i) {
  const e = graph.edges[i];
  const key = edgeKeyOf(e.a, e.b);
  paint('edge', key, tokenText([e.a, e.b], null, true, '-'),
    (g) => { const f = g.edges.find((x) => edgeKeyOf(x.a, x.b) === key); return f ? f.color : null; });
}
function paintNode(name) {
  paint('node', name, tokenText([name], null, false, '-'), (g) => g.nodeColors.get(name) || null);
}

function paint(kind, key, itemText, colorOf) {
  flushInput();
  if (editing) closeEditor();
  const want = paintColor === 'none' ? null : resolveColor(paintColor);
  const before = input.value;
  const text = setModifier(before, {
    callsOf: (g) => g.colorCalls,
    own: (it) => it.kind === kind && it.keys.length === 1 && it.keys[0] === key,
    rebuild: (c, rest) => `color(${c.colorText}, ${rest.map((it) => it.text).join(' ')})`,
    isRight: (g) => colorOf(g) === want,
    candidate: (c) => resolveColor(c.colorText) === want,
    addText: (c) => (c.items.length ? ' ' : ', ') + itemText,
    newLine: `color(${paintColor}, ${itemText})`,
  });
  if (text === before) return;
  input.value = text;
  applyText();
}

// Shared by color(...) and weight(...): lines that modify things defined elsewhere.
//   1. take the target out of every call that names exactly it (own); a call left empty is removed
//   2. if the result isn't right yet, add the item to the last candidate call, or else to a new line
function setModifier(text, { callsOf, own, rebuild, isRight, candidate, addText, newLine }) {
  if (own) {
    const reps = [];
    for (const c of callsOf(parse(text))) {
      if (!c.items.some(own)) continue;
      const rest = c.items.filter((it) => !own(it));
      reps.push(rest.length ? { start: c.start, end: c.end, text: rebuild(c, rest) } : removeCallSpan(text, c));
    }
    text = replaceSpans(text, reps);
  }
  if (isRight(parse(text))) return text;
  const cands = callsOf(parse(text)).filter(candidate);
  if (cands.length) {
    const c = cands[cands.length - 1];
    const tryText = replaceSpans(text, [{ start: c.insert, end: c.insert, text: addText(c) }]);
    if (isRight(parse(tryText))) return tryText;
  }
  return text.replace(/\s*$/, '') + (text.trim() ? '\n' : '') + newLine;
}

// span that removes a whole color(...) call, with its line if nothing else is on it
function removeCallSpan(text, c) {
  const lineStart = text.lastIndexOf('\n', c.start - 1) + 1;
  let lineEnd = text.indexOf('\n', c.end);
  if (lineEnd < 0) lineEnd = text.length;
  if (!text.slice(lineStart, c.start).trim() && !text.slice(c.end, lineEnd).trim()) {
    if (lineEnd < text.length) return { start: lineStart, end: lineEnd + 1, text: '' };
    return { start: Math.max(0, lineStart - 1), end: lineEnd, text: '' };
  }
  let end = c.end;
  while (end < lineEnd && /[ \t,;]/.test(text[end])) end++;
  return { start: c.start, end, text: '' };
}

const paintBtn = document.getElementById('btn-paint');
const paletteEl = document.getElementById('palette');
const customColor = document.getElementById('custom-color');
function setPainting(on) {
  painting = on;
  paintBtn.setAttribute('aria-pressed', String(on));
  svg.classList.toggle('painting', on);
  if (on && editing) closeEditor();
}
function selectPaint(colorText) {
  paintColor = colorText;
  for (const b of paletteEl.querySelectorAll('[data-color]')) {
    b.setAttribute('aria-checked', String(b.dataset.color === colorText));
  }
  customColor.parentElement.classList.toggle('selected', colorText.startsWith('#'));
  setPainting(true);
}
PAINT_COLORS.forEach((name, k) => {
  const b = document.createElement('button');
  b.type = 'button';
  b.className = 'swatch';
  b.dataset.color = name;
  b.style.background = resolveColor(name);
  b.title = `${name}（快捷鍵 ${k + 1}）`;
  b.setAttribute('role', 'radio');
  b.addEventListener('click', () => selectPaint(name));
  paletteEl.insertBefore(b, customColor.parentElement);
});
{
  const b = document.createElement('button');
  b.type = 'button';
  b.className = 'swatch none';
  b.dataset.color = 'none';
  b.title = '清除顏色（快捷鍵 0）';
  b.setAttribute('role', 'radio');
  b.addEventListener('click', () => selectPaint('none'));
  paletteEl.insertBefore(b, customColor.parentElement);
}
customColor.addEventListener('input', () => selectPaint(customColor.value.toLowerCase()));
customColor.addEventListener('click', () => selectPaint(customColor.value.toLowerCase()));
paintBtn.addEventListener('click', () => setPainting(!painting));
selectPaint('red');
setPainting(false);

// in paint mode: 1–8 pick a colour, 0 = clear, Esc leaves paint mode
document.addEventListener('keydown', (e) => {
  if (!painting || e.ctrlKey || e.metaKey || e.altKey) return;
  const t = e.target;
  if (t === input || t === editor || (t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA'))) return;
  if (e.key === 'Escape') { setPainting(false); return; }
  if (/^[0-8]$/.test(e.key)) {
    selectPaint(e.key === '0' ? 'none' : PAINT_COLORS[Number(e.key) - 1]);
    e.preventDefault();
  }
});

const CLICK_SLOP = 4;   // px of movement before a press becomes a drag instead of a click

// ---- two-finger pinch: zoom and pan together (touch screens) ----
const touches = new Map();   // pointerId -> {x, y} of pointers currently down on the canvas
let pinch = null;            // { d0, s0, w0 } while two fingers are down
function pinchInfo() {
  const [p, q] = [...touches.values()];
  return { d: Math.hypot(p.x - q.x, p.y - q.y) || 1, mx: (p.x + q.x) / 2, my: (p.y + q.y) / 2 };
}
svg.addEventListener('pointerdown', (e) => {
  cancelViewAnim();   // the user takes over the view
  if (e.pointerType !== 'touch') return;
  touches.set(e.pointerId, { x: e.clientX, y: e.clientY });
  if (touches.size === 2) {
    // a second finger turns whatever the first one was doing into a pinch
    if (drag && drag.moved && drag.type === 'node') commitHistory();
    drag = null;
    svg.classList.remove('panning');
    if (editing) editor.blur();
    try { svg.setPointerCapture(e.pointerId); } catch (_) { /* ignore */ }
    const { d, mx, my } = pinchInfo();
    pinch = { d0: d, s0: view.s, w0: clientToWorld(mx, my) };
    render();
  }
}, true);
svg.addEventListener('pointermove', (e) => {
  if (!touches.has(e.pointerId)) return;
  touches.set(e.pointerId, { x: e.clientX, y: e.clientY });
  if (!pinch || touches.size < 2) return;
  e.stopImmediatePropagation();
  const { d, mx, my } = pinchInfo();
  const { w, h, left, top } = svgSize();
  view.s = Math.min(8, Math.max(0.1, pinch.s0 * d / pinch.d0));
  // keep the world point that was between the fingers between them
  view.cx = pinch.w0.x - (mx - left - w / 2) / view.s;
  view.cy = pinch.w0.y - (my - top - h / 2) / view.s;
  render();
}, true);
function pointerGone(e) {
  touches.delete(e.pointerId);
  if (pinch && touches.size < 2) { pinch = null; save(); }
}
svg.addEventListener('pointerup', pointerGone, true);
svg.addEventListener('pointercancel', pointerGone, true);

svg.addEventListener('pointerdown', (e) => {
  if (e.button !== 0 || pinch || touches.size > 1) return;
  // if the graph was just rebuilt from pending typing, what's under the pointer may be stale
  const stale = flushInput();
  const nodeEl = e.target.closest('[data-node]');
  const edgeEl = e.target.closest('[data-edge]');
  try { svg.setPointerCapture(e.pointerId); } catch (_) { /* synthetic or already-released pointer */ }
  const base = { sx: e.clientX, sy: e.clientY, moved: false, stale };
  if (nodeEl && pos.has(nodeEl.getAttribute('data-node'))) {
    const name = nodeEl.getAttribute('data-node');
    const w = clientToWorld(e.clientX, e.clientY);
    const p = pos.get(name);
    drag = { ...base, type: 'node', name, ox: w.x - p.x, oy: w.y - p.y };
    render();
  } else {
    const edge = edgeEl ? Number(edgeEl.getAttribute('data-edge')) : null;
    drag = { ...base, type: 'pan', edge, cx: view.cx, cy: view.cy };
  }
});

svg.addEventListener('pointermove', (e) => {
  if (!drag) return;
  if (!drag.moved) {
    if (Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) < CLICK_SLOP) return;
    drag.moved = true;
    if (drag.type === 'pan') svg.classList.add('panning');
  }
  if (drag.type === 'node') {
    const w = clientToWorld(e.clientX, e.clientY);
    pos.set(drag.name, { x: w.x - drag.ox, y: w.y - drag.oy });
  } else {
    view.cx = drag.cx - (e.clientX - drag.sx) / view.s;
    view.cy = drag.cy - (e.clientY - drag.sy) / view.s;
  }
  render();
});

function endDrag(e) {
  if (!drag) return;
  const d = drag;
  drag = null;
  svg.classList.remove('panning');
  render();
  if (d.moved) { save(); if (d.type === 'node') commitHistory(); return; }
  if (e.type !== 'pointerup' || d.stale) return;
  // a click, not a drag
  if (painting) {
    if (d.type === 'node') paintNode(d.name);
    else if (d.edge !== null && d.edge < graph.edges.length) paintEdge(d.edge);
    return;
  }
  if (d.type === 'node') editNode(d.name);
  else if (d.edge !== null && d.edge < graph.edges.length) editEdge(d.edge);
}
svg.addEventListener('pointerup', endDrag);
svg.addEventListener('pointercancel', endDrag);

svg.addEventListener('wheel', (e) => {
  e.preventDefault();
  cancelViewAnim();
  if (editing) editor.blur();   // the editor would no longer sit on its node/edge
  const { w, h, left, top } = svgSize();
  const before = clientToWorld(e.clientX, e.clientY);
  const factor = Math.exp(-e.deltaY * 0.0015);
  view.s = Math.min(8, Math.max(0.1, view.s * factor));
  // keep the world point under the cursor fixed
  view.cx = before.x - (e.clientX - left - w / 2) / view.s;
  view.cy = before.y - (e.clientY - top - h / 2) / view.s;
  render();
  save();
}, { passive: false });

let inputTimer = null;
input.addEventListener('input', () => {
  clearTimeout(inputTimer);
  inputTimer = setTimeout(() => { inputTimer = null; applyText(); }, 250);
  updateUndoButtons();
});

document.getElementById('btn-layout').addEventListener('click', () => runLayout(null, { fitAfter: true }));
document.getElementById('btn-shuffle').addEventListener('click', () => {
  const r = 50 * Math.sqrt(graph.nodes.length + 1);
  for (const n of graph.nodes) pos.set(n, { x: (Math.random() - 0.5) * r, y: (Math.random() - 0.5) * r });
  runLayout(null, { iterations: 400, fitAfter: true });
});
document.getElementById('btn-fit').addEventListener('click', () => { fitView(); save(); });
document.getElementById('btn-reroll').addEventListener('click', reroll);

// 🎲: write new seeds into every Gnp(...) / Gnm(...) in the text, then lay out again every node
// whose neighbours changed.
// The seed lives in the text, so the result is kept by undo, export/import and retyping.
function reroll() {
  flushInput();
  if (editing) closeEditor();
  const g = parse(input.value);
  if (!g.randoms.length) {
    notify('文字裡沒有 Gnp(...) 或 Gnm(...)，例如 Gnp(10, 0.3)');
    return;
  }
  const used = new Set();
  const reps = g.randoms.map((r) => {
    let seed;
    do seed = String(1 + Math.floor(Math.random() * 99999)); while (used.has(seed));
    used.add(seed);
    return r.seed
      ? { start: r.seed.start, end: r.seed.end, text: ' ' + seed }
      : { start: r.insert, end: r.insert, text: ', ' + seed };
  });
  input.value = replaceSpans(input.value, reps);
  applyText(true);
}
document.getElementById('btn-export').addEventListener('click', exportJSON);
document.getElementById('btn-copy').addEventListener('click', copyJSON);
document.getElementById('btn-svg').addEventListener('click', exportSVG);
document.getElementById('btn-png').addEventListener('click', exportPNG);

const fileInput = document.getElementById('file');
document.getElementById('btn-import').addEventListener('click', () => fileInput.click());
fileInput.addEventListener('change', () => {
  if (fileInput.files[0]) importFile(fileInput.files[0]);
  fileInput.value = '';
});

// drag & drop a JSON file anywhere on the page
document.addEventListener('dragover', (e) => e.preventDefault());
document.addEventListener('drop', (e) => {
  e.preventDefault();
  const f = e.dataTransfer.files[0];
  if (f) importFile(f);
});

// on phones the help sections start closed so the buttons stay near the canvas
if (window.matchMedia('(max-width: 760px)').matches) {
  for (const d of document.querySelectorAll('#panel details')) d.open = false;
}

window.addEventListener('resize', () => {
  if (editing) editor.blur();   // the editor would no longer sit on its node/edge
  render();
});

const kindRadios = document.querySelectorAll('input[name="kind"]');
function setDirected(value) {
  directed = value;
  for (const r of kindRadios) r.checked = (r.value === 'directed') === value;
  updateLayoutControls();
}
for (const r of kindRadios) {
  r.addEventListener('change', () => {
    // products and complements depend on direction, so rebuild the graph from the text
    if (!r.checked) return;
    directed = r.value === 'directed';
    if (!directed && layoutMode === 'scc') {
      setLayoutMode('force');
      notify('SCC＋DAG 排版只適用於有向圖，已改回力導向');
    }
    updateLayoutControls();
    applyText();
  });
}

const layoutRadios = document.querySelectorAll('input[name="layout"]');
function setLayoutMode(mode) {
  layoutMode = mode;
  if (mode === 'force') layoutNote = '';
  for (const r of layoutRadios) r.checked = r.value === mode;
  updateLayoutControls();
}
function updateLayoutControls() {
  for (const r of layoutRadios) {
    if (r.value !== 'scc') continue;
    r.disabled = !directed;
    r.parentElement.title = directed
      ? '每個強連通分量畫成一圈，分量依照它們形成的 DAG 由上往下分層'
      : 'SCC＋DAG 只適用於有向圖（先切到「有向圖」）';
  }
  document.getElementById('btn-shuffle').disabled = layoutMode !== 'force';
}
for (const r of layoutRadios) {
  r.parentElement.addEventListener('click', (e) => {
    // the label passes the click on to its (hidden) radio, which bubbles back here: handle it once
    if (e.target === r) return;
    // a greyed-out option would otherwise ignore the click silently
    if (r.disabled) { notify('SCC＋DAG 只適用於有向圖：請先切到上面的「有向圖」'); return; }
    // Clicking the option that is already selected fires no 'change' event, so it used to do
    // nothing, e.g. after a reload restored SCC＋DAG as the mode. Now it lays the graph out again.
    if (r.checked) {
      flushInput();
      runLayout(null, { fitAfter: true });
    }
  });
  r.addEventListener('change', () => {
    if (!r.checked) return;
    flushInput();
    setLayoutMode(r.value);
    save();
    runLayout(null, { fitAfter: true });   // the force layout starts from where the nodes are now
  });
}

const labelRadios = document.querySelectorAll('input[name="labels"]');
function setLabels(value) {
  showLabels = value;
  for (const r of labelRadios) r.checked = (r.value === 'show') === value;
}
for (const r of labelRadios) {
  r.addEventListener('change', () => {
    if (r.checked) { showLabels = r.value === 'show'; render(); save(); commitHistory(); }
  });
}

undoBtn.addEventListener('click', undo);
redoBtn.addEventListener('click', redo);

// Ctrl+Z / Cmd+Z undo; Ctrl+Shift+Z, Cmd+Shift+Z or Ctrl+Y redo.
// Also inside the text box, so typing and canvas edits share one history.
// The inline name/weight editor keeps the browser's own undo for its text.
document.addEventListener('keydown', (e) => {
  if (e.isComposing || e.altKey || !(e.ctrlKey || e.metaKey) || e.target === editor) return;
  const k = e.key.toLowerCase();
  if (k === 'z' && !e.shiftKey) { e.preventDefault(); undo(); }
  else if ((k === 'z' && e.shiftKey) || k === 'y') { e.preventDefault(); redo(); }
});

// ---------- startup ----------
(function init() {
  updateLayoutControls();
  try {
    const saved = localStorage.getItem(STORAGE_KEY);
    if (saved) { loadSnapshot(JSON.parse(saved)); return; }
  } catch (_) { /* fall through to default */ }
  input.value = 'a b c ab bc';
  applyText();
})();
