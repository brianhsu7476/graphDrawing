'use strict';
/*
 * Structural layouts. Pure functions (no DOM), so they can be tested in node.
 *
 *   sccLayout(nodes, edges)        directed: every strongly connected component is a ring; the
 *                                  components are laid out in layers following their DAG
 *                                  (condensation), so edges between components point downwards
 *   blockCutLayout(nodes, edges)   undirected (direction ignored): every biconnected block is a
 *                                  ring; blocks hang off their cut vertices like a block-cut tree
 *                                  (圓方樹), rooted at the tree's centre
 *
 * nodes: string[], edges: [{a, b}]. Both return Map name -> {x, y} (pixels, any origin).
 * Also exported for testing: stronglyConnected, biconnectedBlocks.
 */
(function (root) {
  const EDGE = 90;        // target distance between neighbours on a ring
  const NODE = 24;        // room for a node around its centre
  const GAP = 50;         // space between rings side by side
  const LAYER_GAP = 90;   // space between layers

  // ring of m nodes with neighbours EDGE apart (m = 2: a segment of length EDGE)
  const ringRadius = (m) => (m <= 1 ? 0 : m === 2 ? EDGE / 2 : EDGE / (2 * Math.sin(Math.PI / m)));

  // ---------- SCC + DAG ----------
  // Tarjan, iterative. Components come out in reverse topological order (sinks first).
  function stronglyConnected(nodes, edges) {
    const out = new Map(nodes.map((v) => [v, []]));
    for (const { a, b } of edges) if (a !== b && out.has(a) && out.has(b)) out.get(a).push(b);
    const index = new Map(), low = new Map(), onStack = new Set(), stack = [], comps = [];
    let counter = 0;
    for (const s of nodes) {
      if (index.has(s)) continue;
      const work = [{ v: s, i: 0 }];
      index.set(s, counter); low.set(s, counter); counter++;
      stack.push(s); onStack.add(s);
      while (work.length) {
        const fr = work[work.length - 1];
        const nb = out.get(fr.v);
        if (fr.i < nb.length) {
          const w = nb[fr.i++];
          if (!index.has(w)) {
            index.set(w, counter); low.set(w, counter); counter++;
            stack.push(w); onStack.add(w);
            work.push({ v: w, i: 0 });
          } else if (onStack.has(w)) {
            low.set(fr.v, Math.min(low.get(fr.v), index.get(w)));
          }
          continue;
        }
        work.pop();
        if (work.length) {
          const u = work[work.length - 1].v;
          low.set(u, Math.min(low.get(u), low.get(fr.v)));
        }
        if (low.get(fr.v) === index.get(fr.v)) {
          const comp = [];
          let w;
          do { w = stack.pop(); onStack.delete(w); comp.push(w); } while (w !== fr.v);
          comps.push(comp);
        }
      }
    }
    return comps;
  }

  // order the nodes of a group so that neighbours tend to be next to each other on its ring:
  // depth-first preorder inside the group, starting at `start`
  function ringOrder(group, start, nb) {
    const inGroup = new Set(group), seen = new Set(), order = [];
    const visit = (s) => {
      const st = [s];
      while (st.length) {
        const v = st.pop();
        if (seen.has(v)) continue;
        seen.add(v);
        order.push(v);
        const next = nb.get(v).filter((w) => inGroup.has(w) && !seen.has(w));
        for (let i = next.length - 1; i >= 0; i--) st.push(next[i]);
      }
    };
    visit(start);
    for (const v of group) if (!seen.has(v)) visit(v);
    return order;
  }

  function sccLayout(nodes, edges) {
    const pos = new Map();
    if (!nodes.length) return pos;
    const comps = stronglyConnected(nodes, edges).reverse();        // topological order
    const compOf = new Map();
    comps.forEach((c, i) => c.forEach((v) => compOf.set(v, i)));
    const outNb = new Map(nodes.map((v) => [v, []]));
    const preds = comps.map(() => new Set()), succs = comps.map(() => new Set());
    for (const { a, b } of edges) {
      if (a === b || !compOf.has(a) || !compOf.has(b)) continue;
      outNb.get(a).push(b);
      const ca = compOf.get(a), cb = compOf.get(b);
      if (ca !== cb) { succs[ca].add(cb); preds[cb].add(ca); }
    }
    // layer = longest path from a source component
    const layer = comps.map(() => 0);
    comps.forEach((_, i) => { for (const p of preds[i]) layer[i] = Math.max(layer[i], layer[p] + 1); });
    const layers = [];
    comps.forEach((_, i) => { (layers[layer[i]] = layers[layer[i]] || []).push(i); });

    const r = comps.map((c) => ringRadius(c.length));
    const half = (i) => r[i] + NODE;
    const x = comps.map(() => 0);

    // place one layer: each component as close to its wanted x as possible without overlapping
    const place = (ids, want) => {
      ids.sort((p, q) => want(p) - want(q) || p - q);
      let right = -Infinity;
      for (const i of ids) {
        x[i] = Math.max(want(i), right + GAP + half(i));
        right = x[i] + half(i);
      }
      const shift = ids.reduce((s, i) => s + (want(i) - x[i]), 0) / ids.length;   // re-centre
      for (const i of ids) x[i] += shift;
    };
    const mean = (set, fallback) => (set.size ? [...set].reduce((s, j) => s + x[j], 0) / set.size : fallback);
    // first pass: just packed left to right
    for (const ids of layers) {
      let cur = 0;
      for (const i of ids) { x[i] = cur + half(i); cur += 2 * half(i) + GAP; }
      const c = cur / 2;
      for (const i of ids) x[i] -= c;
    }
    // barycentre sweeps: down using predecessors, up using successors, down again
    for (let L = 1; L < layers.length; L++) place(layers[L], (i) => mean(preds[i], x[i]));
    for (let L = layers.length - 2; L >= 0; L--) place(layers[L], (i) => mean(succs[i], x[i]));
    for (let L = 1; L < layers.length; L++) place(layers[L], (i) => mean(preds[i], x[i]));

    // rings, layer by layer from the top
    let y = 0;
    layers.forEach((ids, L) => {
      const h = Math.max(...ids.map((i) => r[i]));
      if (L > 0) y += LAYER_GAP + NODE * 2;
      y += h;
      for (const i of ids) {
        const order = ringOrder(comps[i], comps[i][comps[i].length - 1], outNb);
        const m = order.length;
        order.forEach((v, k) => {
          const ang = -Math.PI / 2 + (2 * Math.PI * k) / m;
          pos.set(v, { x: x[i] + r[i] * Math.cos(ang), y: y + r[i] * Math.sin(ang) });
        });
      }
      y += h;
    });
    return pos;
  }

  // ---------- block-cut tree (圓方樹) ----------
  // Biconnected blocks of the underlying simple undirected graph (Hopcroft–Tarjan with an edge
  // stack, iterative). A bridge is a block of 2 nodes; an isolated node is a block of 1.
  function undirectedNeighbours(nodes, edges) {
    const nb = new Map(nodes.map((v) => [v, new Set()]));
    for (const { a, b } of edges) {
      if (a === b || !nb.has(a) || !nb.has(b)) continue;
      nb.get(a).add(b); nb.get(b).add(a);
    }
    return new Map([...nb].map(([v, s]) => [v, [...s]]));
  }
  function biconnectedBlocks(nodes, edges) {
    const nb = undirectedNeighbours(nodes, edges);
    const disc = new Map(), low = new Map(), blocks = [];
    let t = 0;
    for (const s of nodes) {
      if (disc.has(s)) continue;
      disc.set(s, t); low.set(s, t); t++;
      if (!nb.get(s).length) { blocks.push([s]); continue; }
      const estack = [];
      const work = [{ v: s, p: null, i: 0 }];
      while (work.length) {
        const fr = work[work.length - 1];
        const ns = nb.get(fr.v);
        if (fr.i < ns.length) {
          const w = ns[fr.i++];
          if (w === fr.p) continue;
          if (!disc.has(w)) {
            estack.push([fr.v, w]);
            disc.set(w, t); low.set(w, t); t++;
            work.push({ v: w, p: fr.v, i: 0 });
          } else if (disc.get(w) < disc.get(fr.v)) {
            estack.push([fr.v, w]);
            low.set(fr.v, Math.min(low.get(fr.v), disc.get(w)));
          }
          continue;
        }
        work.pop();
        if (fr.p === null) continue;
        const u = fr.p;
        low.set(u, Math.min(low.get(u), low.get(fr.v)));
        if (low.get(fr.v) >= disc.get(u)) {
          const set = new Set();
          let e;
          do { e = estack.pop(); set.add(e[0]); set.add(e[1]); } while (!(e[0] === u && e[1] === fr.v));
          blocks.push(nodes.filter((v) => set.has(v)));   // keep the input order
        }
      }
    }
    return blocks;
  }

  function blockCutLayout(nodes, edges) {
    const pos = new Map();
    if (!nodes.length) return pos;
    const nb = undirectedNeighbours(nodes, edges);
    const blocks = biconnectedBlocks(nodes, edges);
    const blocksOf = new Map(nodes.map((v) => [v, []]));
    blocks.forEach((B, i) => B.forEach((v) => blocksOf.get(v).push(i)));
    const isCut = (v) => blocksOf.get(v).length > 1;

    // the block-cut tree: 'b<i>' for blocks, 'c<name>' for cut vertices
    const tree = new Map();
    const link = (p, q) => {
      if (!tree.has(p)) tree.set(p, []);
      if (!tree.has(q)) tree.set(q, []);
      tree.get(p).push(q); tree.get(q).push(p);
    };
    blocks.forEach((B, i) => {
      tree.set('b' + i, tree.get('b' + i) || []);
      for (const v of B) if (isCut(v)) link('b' + i, 'c' + v);
    });

    // Local drawing of block B hanging from c: c at the origin, the block's ring below (+y).
    // Returns Map name -> point, including c.
    const angleFromDown = (p) => Math.atan2(p.x, p.y);   // 0 = straight down
    // room outside a corner of a ring of m nodes: everything but the polygon's inner angle, minus
    // on each side the same ~55 px gap kept between blocks, so hanging blocks don't touch the ring
    const SIDE = 2 * Math.asin(55 / (2 * EDGE));
    const freeAngle = (m) => Math.max(Math.PI, Math.PI + (2 * Math.PI) / m - 2 * SIDE);
    function hang(bi, c) {
      const B = blocks[bi];
      const order = ringOrder(B, c, nb);
      const m = order.length, r = ringRadius(m);
      const pts = new Map();
      const center = { x: 0, y: r };
      order.forEach((v, k) => {
        const ang = -Math.PI / 2 + (2 * Math.PI * k) / m;
        pts.set(v, { x: center.x + r * Math.cos(ang), y: center.y + r * Math.sin(ang) });
      });
      for (const v of order) {
        if (v === c) continue;
        const kids = blocksOf.get(v).filter((j) => j !== bi);
        if (!kids.length) continue;
        const p = pts.get(v);
        let u = { x: p.x - center.x, y: p.y - center.y };
        const len = Math.hypot(u.x, u.y) || 1;
        u = { x: u.x / len, y: u.y / len };
        fan(v, p, u, kids, freeAngle(m), pts);
      }
      return pts;
    }
    // hang the blocks `kids` off v (at point p), spread around direction u within `spread` radians
    function fan(v, p, u, kids, spread, pts) {
      const subs = kids.map((j) => {
        const sp = hang(j, v);
        let a = 0.05;   // half the angle this subtree needs, seen from v (a bridge needs almost none)
        for (const q of sp.values()) if (Math.hypot(q.x, q.y) > 1) a = Math.max(a, Math.abs(angleFromDown(q)));
        return { sp, a: Math.min(a, Math.PI / 2) };
      });
      // all the way round: as many gaps as subtrees; otherwise one fewer
      const gaps = spread >= 2 * Math.PI - 1e-9 ? subs.length : subs.length - 1;
      // gap angle so the nearest nodes of neighbouring blocks are ~55 px apart at distance EDGE * f
      const padFor = (f) => 2 * Math.asin(Math.min(1, 55 / (2 * EDGE * f)));
      const need = (f) => subs.reduce((s, x) => s + 2 * x.a, 0) + padFor(f) * gaps;
      // not enough room: push the blocks further out (the gaps then need a smaller angle)
      let f = 1;
      while (need(f) > spread && f < 2.5) f *= 1.05;
      const pad = padFor(f);
      let total = subs.reduce((s, x) => s + 2 * x.a, 0) + pad * Math.max(0, subs.length - 1);
      const k = need(f) > spread ? spread / need(f) : 1;   // still too tight: squeeze
      total *= k;
      const base = Math.atan2(u.x, u.y);                // angle of u measured from down
      let cur = base - total / 2;
      for (const s of subs) {
        const dir = cur + s.a * k;
        cur += (2 * s.a + pad) * k;
        // scale by f, rotate so the subtree's "down" points along dir, then move it to p
        const cos = Math.cos(-dir) * f, sin = Math.sin(-dir) * f;
        for (const [w, q] of s.sp) {
          if (w === v) continue;
          pts.set(w, { x: p.x + q.x * cos - q.y * sin, y: p.y + q.x * sin + q.y * cos });
        }
      }
    }

    // one drawing per connected piece, rooted at the centre of its part of the tree
    const done = new Set();
    const pieces = [];
    for (const start of tree.keys()) {
      if (done.has(start)) continue;
      const comp = [];
      const st = [start];
      done.add(start);
      while (st.length) { const x = st.pop(); comp.push(x); for (const y of tree.get(x)) if (!done.has(y)) { done.add(y); st.push(y); } }
      // centre: strip leaves until one or two remain
      const deg = new Map(comp.map((x) => [x, tree.get(x).length]));
      let leaves = comp.filter((x) => deg.get(x) <= 1), left = comp.length;
      while (left > 2) {
        const next = [];
        for (const l of leaves) {
          left--;
          for (const y of tree.get(l)) { deg.set(y, deg.get(y) - 1); if (deg.get(y) === 1) next.push(y); }
        }
        leaves = next;
      }
      // prefer a block as the root if the centre is a pair
      const rootId = leaves.find((x) => x[0] === 'b') || leaves[0];
      let pts;
      if (rootId[0] === 'b') {
        const bi = Number(rootId.slice(1)), B = blocks[bi];
        // the root block's ring is centred at the origin; everything else hangs outwards
        const order = ringOrder(B, B[0], nb), m = order.length, r = ringRadius(m);
        pts = new Map();
        order.forEach((v, k) => {
          const ang = -Math.PI / 2 + (2 * Math.PI * k) / m;
          pts.set(v, { x: r * Math.cos(ang), y: r * Math.sin(ang) });
        });
        for (const v of order) {
          const kids = blocksOf.get(v).filter((j) => j !== bi);
          if (!kids.length) continue;
          const p = pts.get(v);
          const len = Math.hypot(p.x, p.y);
          const u = len > 1e-9 ? { x: p.x / len, y: p.y / len } : { x: 0, y: 1 };
          fan(v, p, u, kids, m <= 1 ? 2 * Math.PI : freeAngle(m), pts);
        }
      } else {
        // a cut vertex in the middle: its blocks all around it
        const v = rootId.slice(1);
        pts = new Map([[v, { x: 0, y: 0 }]]);
        fan(v, { x: 0, y: 0 }, { x: 0, y: 1 }, blocksOf.get(v), 2 * Math.PI, pts);
      }
      pieces.push(pts);
    }

    // pieces side by side, centred on the same horizontal line
    let cursor = 0;
    for (const pts of pieces) {
      const xs = [...pts.values()].map((p) => p.x), ys = [...pts.values()].map((p) => p.y);
      const x0 = Math.min(...xs), x1 = Math.max(...xs), cy = (Math.min(...ys) + Math.max(...ys)) / 2;
      for (const [v, p] of pts) pos.set(v, { x: cursor + (p.x - x0) + NODE, y: p.y - cy });
      cursor += x1 - x0 + 2 * NODE + GAP;
    }
    return pos;
  }

  const api = { sccLayout, blockCutLayout, stronglyConnected, biconnectedBlocks };
  Object.assign(root, api);
  if (typeof module !== 'undefined') module.exports = api;
})(typeof window !== 'undefined' ? window : globalThis);
