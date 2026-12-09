'use strict';
/*
 * Graph description language. Pure functions, no DOM, so it can be tested in node.
 *
 * The text is read line by line. A line is either
 *   - a definition:   G = <items>          or   G(x, y, z) = <items>
 *   - a list of items to draw (separated by spaces, commas or semicolons)
 * Everything after # on a line is a comment.
 *
 * Items:
 *   a  node1  [xy]  "xy"             nodes ([xy] / "xy" = a node whose name is exactly 2 characters)
 *   "any name"                       quotes make one node name (may contain spaces, -, :, ...)
 *   a"abc"  "x y""z"  node1"x"       with quotes: each quoted name and each run of characters
 *                                    outside quotes is one node; neighbours are joined by edges
 *   ab  a-b  a->b  a>b  a-b-c        edges / paths, optionally followed by :weight
 *   1..5  a..e  v1..v8               ranges of nodes
 *   K(a,b,c)  K(1..3 | 4..6)         clique; complete bi-/multi-partite graph (parts split by |)
 *   P(...)  C(...)  S(center, ...)   path, cycle, star
 *   Petersen  Petersen(a..j)         Petersen graph (outer 5-cycle, spokes, inner pentagram)
 *   G   G(a,b,c)                     a defined graph, as is or with its nodes replaced
 *   union(G,H)  join(G,H)  comp(G)   union, join (add every edge between), complement
 *   line(G)                          line graph; nodes are named a–b (directed: a→b)
 *   cart(G,H)  tensor(G,H)  strong(G,H)  lex(G,H)   graph products; nodes are named (g,h)
 *
 * Result:
 *   nodes      node names in order of first appearance
 *   edges      { a, b, w, tok, seg }  tok = index into tokens when the edge was typed directly
 *              at the top level (so its weight can be edited in place), otherwise null
 *   tokens     directly typed top-level tokens with their text spans { start, end, parts, w, short, sep }
 *   spans      Map name -> [{start, end}] node names typed as arguments of top-level calls, e.g. K(a,b)
 *   generated  Set of node names that come (also) from a range, a definition or an operation;
 *              those cannot be renamed by rewriting the text
 *   hints      Map name -> { x, y, group, scale } suggested positions (unit circle) for graphs with
 *              a well-known drawing, e.g. Petersen or line(Petersen) typed at the top level;
 *              group = one per occurrence, scale = how large to draw it (1 = normal)
 *   errors     [{ line, msg }]
 *   defNames   Set of defined graph names
 */
(function (root) {
  const VERTEX_FUNCS = new Set(['K', 'P', 'C', 'S', 'Petersen']);
  const GRAPH_FUNCS = new Set(['union', 'join', 'comp', 'cart', 'tensor', 'strong', 'lex', 'line']);
  const MAX_LINE_EDGES = 2000;
  const IDENT = /^[A-Za-z_][A-Za-z0-9_]*$/;
  const DEF_RE = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:\(([^()]*)\))?\s*=([\s\S]*)$/;
  const MAX_RANGE = 1000;
  const MAX_PRODUCT = 2000;

  class Fail extends Error {}
  const fail = (msg) => { throw new Fail(msg); };

  // Split s at depth-0 characters for which isSep is true. Brackets ( ) [ ] nest.
  // Returns non-empty pieces with absolute start offsets (base = offset of s in the whole text).
  // Nothing inside "..." counts (separators, brackets).
  function splitTop(s, base, isSep) {
    const out = [];
    let depth = 0, start = -1, inQuote = false;
    for (let i = 0; i <= s.length; i++) {
      const ch = s[i];
      if (i === s.length || (!inQuote && depth === 0 && isSep(ch))) {
        if (start >= 0) out.push({ text: s.slice(start, i), start: base + start });
        start = -1;
        continue;
      }
      if (ch === '"') inQuote = !inQuote;
      else if (!inQuote && (ch === '(' || ch === '[')) depth++;
      else if (!inQuote && (ch === ')' || ch === ']') && depth > 0) depth--;
      if (start < 0) start = i;
    }
    return out;
  }

  // index of the first ch outside quotes, or -1
  function indexOutside(s, ch) {
    let inQuote = false;
    for (let i = 0; i < s.length; i++) {
      if (s[i] === '"') inQuote = !inQuote;
      else if (!inQuote && s[i] === ch) return i;
    }
    return -1;
  }

  // 'a"b c"d' -> [{ text: 'a', q: false }, { text: 'b c', q: true }, { text: 'd', q: false }]
  function quoteSegments(s) {
    const segs = [];
    let i = 0;
    while (i < s.length) {
      if (s[i] === '"') {
        const j = s.indexOf('"', i + 1);
        if (j < 0) fail(`「${s}」：引號沒有配對`);
        segs.push({ text: s.slice(i + 1, j), q: true });
        i = j + 1;
      } else {
        const j = s.indexOf('"', i);
        const end = j < 0 ? s.length : j;
        segs.push({ text: s.slice(i, end), q: false });
        i = end;
      }
    }
    return segs;
  }
  const isSpaceSep = (ch) => /[\s,;]/.test(ch);

  function balanced(s) {
    let d = 0, inQuote = false;
    for (const ch of s) {
      if (ch === '"') { inQuote = !inQuote; continue; }
      if (inQuote) continue;
      if (ch === '(' || ch === '[') d++;
      else if (ch === ')' || ch === ']') { d--; if (d < 0) return false; }
    }
    return d === 0;
  }

  // 'K(a,b)' -> { name: 'K', inner: 'a,b', innerOffset: 2 }
  function parseCall(t) {
    const m = t.match(/^([A-Za-z_][A-Za-z0-9_]*)\(/);
    if (!m) return null;
    const open = m[1].length;
    let d = 0, inQuote = false;
    for (let i = open; i < t.length; i++) {
      if (t[i] === '"') { inQuote = !inQuote; continue; }
      if (inQuote) continue;
      if (t[i] === '(') d++;
      else if (t[i] === ')' && --d === 0) {
        if (i !== t.length - 1) fail(`「${t}」：右括號後面不能再接東西`);
        return { name: m[1], inner: t.slice(open + 1, i), innerOffset: open + 1 };
      }
    }
    fail(`「${t}」：括號沒有配對`);
  }

  // '1..5' 'v1..v8' 'v1..8' 'a..e' -> list of names, otherwise null
  function expandRange(t) {
    let m = t.match(/^([^\d.]*)(\d+)\.\.(?:([^\d.]*))(\d+)$/);
    if (m && (m[3] === '' || m[3] === m[1])) {
      const a = parseInt(m[2], 10), b = parseInt(m[4], 10);
      if (Math.abs(b - a) + 1 > MAX_RANGE) fail(`範圍 ${t} 太大（最多 ${MAX_RANGE} 個）`);
      const step = a <= b ? 1 : -1, out = [];
      for (let i = a; i !== b + step; i += step) out.push(m[1] + i);
      return out;
    }
    m = t.match(/^([A-Za-z])\.\.([A-Za-z])$/);
    if (m) {
      const a = m[1].charCodeAt(0), b = m[2].charCodeAt(0);
      if ((m[1] < 'a') !== (m[2] < 'a')) fail(`範圍 ${t} 的大小寫要一致`);
      const step = a <= b ? 1 : -1, out = [];
      for (let i = a; i !== b + step; i += step) out.push(String.fromCharCode(i));
      return out;
    }
    return null;
  }

  // ---------- graph values ----------
  // { vs: [names], vset: Set, es: [{a, b, w, tok, seg, simple}], gen: Set }
  // simple = edge made by a generator/operation; dropped if the same edge exists anyway.
  const newGraph = () => ({ vs: [], vset: new Set(), es: [], gen: new Set() });
  function addV(g, v, gen) {
    if (!g.vset.has(v)) { g.vset.add(v); g.vs.push(v); }
    if (gen) g.gen.add(v);
  }
  function addE(g, a, b, w, meta) {
    addV(g, a); addV(g, b);
    g.es.push({ a, b, w, tok: null, seg: 0, simple: false, ...meta });
  }
  function mergeInto(dst, src) {
    for (const v of src.vs) addV(dst, v);
    for (const v of src.gen) dst.gen.add(v);
    for (const e of src.es) dst.es.push(e);
  }

  function parseGraph(text, directed) {
    const out = {
      nodes: [], edges: [], tokens: [], errors: [],
      spans: new Map(), generated: new Set(), defNames: new Set(), hints: new Map(),
    };
    let hintGroup = 0;

    // ---- lines (offsets are kept so tokens can be rewritten in place) ----
    const lines = [];
    let offset = 0;
    text.split('\n').forEach((raw, i) => {
      const hash = indexOutside(raw, '#');
      lines.push({ text: hash >= 0 ? raw.slice(0, hash) : raw, start: offset, no: i + 1 });
      offset += raw.length + 1;
    });

    // ---- definitions (may be used before or after the line that defines them) ----
    const defs = new Map();
    for (const ln of lines) {
      const m = ln.text.match(DEF_RE);
      if (!m) continue;
      ln.isDef = true;
      const name = m[1];
      if (VERTEX_FUNCS.has(name) || GRAPH_FUNCS.has(name)) {
        out.errors.push({ line: ln.no, msg: `「${name}」是內建名稱，不能重新定義` });
        continue;
      }
      if (defs.has(name)) {
        out.errors.push({ line: ln.no, msg: `「${name}」重複定義（第 ${defs.get(name).line} 行已經定義過）` });
        continue;
      }
      const params = m[2] === undefined ? null : m[2].split(/[\s,]+/).filter(Boolean);
      if (params && new Set(params).size !== params.length) {
        out.errors.push({ line: ln.no, msg: `「${name}」的參數有重複` });
        continue;
      }
      defs.set(name, { name, params, body: m[3], bodyStart: ln.start + ln.text.length - m[3].length, line: ln.no });
      out.defNames.add(name);
    }

    // ctx: { lit, env, stack }
    //   lit   = top level, outside definitions and graph operations: typed text can be edited in place
    //   env   = Map param -> { name, gen } while expanding a definition with parameters
    //   stack = definitions being expanded (to catch G = ... G ...)
    function rename(name, ctx) {
      if (ctx.env && ctx.env.has(name)) return ctx.env.get(name);
      return { name, gen: !ctx.lit };
    }

    function evalItems(s, base, ctx) {
      const pieces = splitTop(s, base, isSpaceSep);
      if (pieces.length === 1) return evalItem(pieces[0], ctx);   // keeps tags such as g.shape
      const g = newGraph();
      for (const piece of pieces) mergeInto(g, evalItem(piece, ctx));
      return g;
    }

    function evalItem(piece, ctx) {
      const t = piece.text;
      const call = parseCall(t);
      if (call) return evalCall(call.name, call.inner, piece.start + call.innerOffset, ctx);
      if (t === 'Petersen') return generator('Petersen', [], [], ctx);   // bare name = default labels
      if (IDENT.test(t) && defs.has(t)) return instantiate(defs.get(t), null, ctx);
      const range = expandRange(t);
      if (range) {
        const g = newGraph();
        for (const v of range) addV(g, v, true);
        return g;
      }
      if (!balanced(t)) fail(`「${t}」：括號沒有配對`);
      return plainToken(piece, ctx);
    }

    // the original syntax: a  node1  [xy]  ab  a-b  a->b  a-b-c  ...:weight
    function plainToken(piece, ctx) {
      const raw = piece.text;
      const colon = indexOutside(raw, ':');
      const body = colon >= 0 ? raw.slice(0, colon) : raw;
      const w = colon >= 0 && colon < raw.length - 1 ? raw.slice(colon + 1) : null;
      if (w !== null && w.includes('"')) fail(`「${raw}」：權重裡不能有引號`);
      const g = newGraph();
      if (!body) return g;

      let parts, short = false, sep = '-', quoted = false;
      const segs = quoteSegments(body);
      const bare = segs.filter((sg) => !sg.q).map((sg) => sg.text).join(' ');
      const bracket = body.match(/^\[(.+)\]$/);
      if (bracket) {
        parts = [bracket[1]];
      } else if (/[->]/.test(bare)) {
        // a-b, "u v"->w, ... : split at - > outside quotes; quoted text stays whole
        sep = bare.match(/-+>|>|-+/)[0];
        parts = [];
        let cur = '', has = false;
        for (const sg of segs) {
          if (sg.q) { cur += sg.text; has = true; continue; }
          const bits = sg.text.split(/-+>?|>/);
          bits.forEach((b, k) => {
            cur += b;
            if (b) has = true;
            if (k < bits.length - 1) { if (has) parts.push(cur); cur = ''; has = false; }
          });
        }
        if (has) parts.push(cur);
      } else if (segs.some((sg) => sg.q)) {
        // a"abc"  "x""y"  node1"x" : every quoted name and every bare run is one node
        parts = segs.map((sg) => sg.text);
        if (parts.some((n) => n === '')) fail(`「${raw}」：引號裡面是空的`);
        short = true;
        quoted = true;
      } else {
        const chars = [...body];
        if (chars.length === 2) { parts = chars; short = true; } else parts = [body];
      }
      if (!parts.length) return g;

      const names = parts.map((p) => rename(p, ctx));
      for (const n of names) addV(g, n.name, n.gen);
      let tok = null;
      if (ctx.lit) {
        tok = out.tokens.length;
        out.tokens.push({ start: piece.start, end: piece.start + raw.length, parts, w, short, sep, quoted });
      }
      for (let i = 0; i + 1 < names.length; i++) addE(g, names[i].name, names[i + 1].name, w, { tok, seg: i });
      return g;
    }

    // arguments of K / P / C / S / a definition: node names, split into parts by |
    function vertexArgs(inner, innerStart, ctx) {
      return splitTop(inner, innerStart, (ch) => ch === '|').map((part) =>
        splitTop(part.text, part.start, isSpaceSep).flatMap((a) => {
          const range = expandRange(a.text);
          if (range) return range.map((v) => ({ ...rename(v, ctx), gen: true }));
          const q = a.text.match(/^"([^"]*)"$/);
          if (q && !q[1]) fail('引號裡面是空的');
          if (!q && (a.text.includes('"') || parseCall(a.text) || /[[\]:>]|-/.test(a.text))) {
            fail(`「${a.text}」：這裡要放節點名稱`);
          }
          const r = rename(q ? q[1] : a.text, ctx);
          if (ctx.lit && !r.gen) {
            if (!out.spans.has(r.name)) out.spans.set(r.name, []);
            out.spans.get(r.name).push({ start: a.start, end: a.start + a.text.length });
          }
          return [r];
        }));
    }

    function evalCall(name, inner, innerStart, ctx) {
      if (VERTEX_FUNCS.has(name) || defs.has(name)) {
        const parts = vertexArgs(inner, innerStart, ctx);
        const flat = parts.flat();
        if (defs.has(name)) {
          if (parts.length > 1) fail(`${name}(...) 不能用 |`);
          return instantiate(defs.get(name), flat, ctx);
        }
        return generator(name, parts, flat, ctx);
      }
      if (GRAPH_FUNCS.has(name)) {
        const inside = { lit: false, env: ctx.env, stack: ctx.stack };
        const args = splitTop(inner, innerStart, (ch) => ch === ',').map((a) => evalItems(a.text, a.start, inside));
        return operation(name, args, ctx);
      }
      fail(`沒有「${name}」這個函式或定義`);
    }

    function generator(name, parts, flat, ctx) {
      const g = newGraph();
      for (const v of flat) addV(g, v.name, v.gen);
      const names = flat.map((v) => v.name);
      const edge = (a, b) => { if (a !== b) addE(g, a, b, null, { simple: true }); };
      if (name === 'K') {
        if (parts.length === 1) {
          for (let i = 0; i < names.length; i++) for (let j = i + 1; j < names.length; j++) edge(names[i], names[j]);
        } else {
          for (let p = 0; p < parts.length; p++) {
            for (let q = p + 1; q < parts.length; q++) {
              for (const u of parts[p]) for (const v of parts[q]) edge(u.name, v.name);
            }
          }
        }
      } else if (name === 'Petersen') {
        if (parts.length > 1) fail('Petersen(...) 不能用 |');
        let ns = names;
        if (!ns.length) {
          ns = Array.from({ length: 10 }, (_, i) => String(i));
          for (const v of ns) addV(g, v, true);
        }
        if (ns.length !== 10) fail(`Petersen(...) 要剛好 10 個節點（外圈 5 個、內圈 5 個），這裡給了 ${ns.length} 個`);
        for (let i = 0; i < 5; i++) {
          edge(ns[i], ns[(i + 1) % 5]);              // outer 5-cycle
          edge(ns[i], ns[i + 5]);                    // spoke
          edge(ns[5 + i], ns[5 + ((i + 2) % 5)]);    // inner pentagram
        }
        g.shape = { kind: 'petersen', ns };   // lets line(...) recognise it
        // the classic picture, only when drawn as is (inside an operation the nodes mean something else)
        if (ctx.lit) {
          const group = hintGroup++;
          for (let i = 0; i < 5; i++) {
            const ang = -Math.PI / 2 + (i * 2 * Math.PI) / 5;
            out.hints.set(ns[i], { x: Math.cos(ang), y: Math.sin(ang), group, scale: 1 });
            out.hints.set(ns[i + 5], { x: 0.5 * Math.cos(ang), y: 0.5 * Math.sin(ang), group, scale: 1 });
          }
        }
      } else {
        if (parts.length > 1) fail(`${name}(...) 不能用 |（只有 K 可以）`);
        if (name === 'P') {
          for (let i = 0; i + 1 < names.length; i++) edge(names[i], names[i + 1]);
        } else if (name === 'C') {
          if (names.length < 3) fail('C(...) 至少要 3 個節點');
          for (let i = 0; i < names.length; i++) edge(names[i], names[(i + 1) % names.length]);
        } else if (name === 'S') {
          if (names.length < 1) fail('S(...) 至少要 1 個節點（中心）');
          for (let i = 1; i < names.length; i++) edge(names[0], names[i]);
        }
      }
      return g;
    }

    function instantiate(def, args, ctx) {
      if (ctx.stack.includes(def.name)) fail(`「${def.name}」的定義繞回了自己`);
      const inner = { lit: false, env: null, stack: [...ctx.stack, def.name] };
      const where = (e) => (e instanceof Fail && !e.message.startsWith('在') ? new Fail(`在 ${def.name} 的定義裡：${e.message}`) : e);

      if (def.params) {
        if (args) {
          if (args.length !== def.params.length) {
            fail(`${def.name} 需要 ${def.params.length} 個節點，這裡給了 ${args.length} 個`);
          }
          inner.env = new Map(def.params.map((p, i) => [p, args[i]]));
        }
        try { return evalItems(def.body, def.bodyStart, inner); } catch (e) { throw where(e); }
      }

      let g;
      try { g = evalItems(def.body, def.bodyStart, inner); } catch (e) { throw where(e); }
      if (!args) return g;
      // no parameter list: its nodes, in order of appearance, are replaced by the arguments
      if (args.length !== g.vs.length) {
        fail(`${def.name} 有 ${g.vs.length} 個節點，這裡給了 ${args.length} 個`);
      }
      const map = new Map(g.vs.map((v, i) => [v, args[i]]));
      const r = newGraph();
      for (const v of g.vs) addV(r, map.get(v).name, map.get(v).gen);
      for (const e of g.es) addE(r, map.get(e.a).name, map.get(e.b).name, e.w, { simple: e.simple });
      if (g.shape) r.shape = { ...g.shape, ns: g.shape.ns.map((v) => map.get(v).name) };
      return r;
    }

    // ---- graph operations ----
    function adjacency(g) {
      const s = new Set();
      for (const e of g.es) {
        s.add(e.a + '\u0000' + e.b);
        if (!directed) s.add(e.b + '\u0000' + e.a);
      }
      return (a, b) => s.has(a + '\u0000' + b);
    }

    // add u-v for every ordered pair passing test (only one of u-v / v-u when undirected)
    function addPairs(g, vs, test) {
      for (let i = 0; i < vs.length; i++) {
        for (let j = directed ? 0 : i; j < vs.length; j++) {
          if (test(vs[i], vs[j], i === j)) addE(g, vs[i], vs[j], null, { simple: true });
        }
      }
    }

    function product(kind, G, H) {
      if (G.vs.length * H.vs.length > MAX_PRODUCT) {
        fail(`乘積會有 ${G.vs.length * H.vs.length} 個節點，太大了（最多 ${MAX_PRODUCT}）`);
      }
      const adjG = adjacency(G), adjH = adjacency(H);
      const pairs = [];
      const g = newGraph();
      for (const a of G.vs) {
        for (const b of H.vs) {
          const name = `(${a},${b})`;
          pairs.push({ name, a, b });
          addV(g, name, true);
        }
      }
      const tests = {
        cart: (p, q) => (p.a === q.a && adjH(p.b, q.b)) || (p.b === q.b && adjG(p.a, q.a)),
        tensor: (p, q) => adjG(p.a, q.a) && adjH(p.b, q.b),
        strong: (p, q) => tests.cart(p, q) || tests.tensor(p, q),
        lex: (p, q) => adjG(p.a, q.a) || (p.a === q.a && adjH(p.b, q.b)),
      };
      const test = tests[kind];
      for (let i = 0; i < pairs.length; i++) {
        for (let j = directed ? 0 : i; j < pairs.length; j++) {
          if (test(pairs[i], pairs[j])) addE(g, pairs[i].name, pairs[j].name, null, { simple: true });
        }
      }
      return g;
    }

    // Line graph: one node per edge of G (parallel edges count once).
    // Undirected: two edges are adjacent when they share an endpoint.
    // Directed: u→v points to v→w.
    function lineGraph(G, ctx) {
      const seen = new Set(), es = [];
      for (const e of G.es) {
        const k = directed || e.a < e.b ? e.a + '\u0000' + e.b : e.b + '\u0000' + e.a;
        if (seen.has(k)) continue;
        seen.add(k);
        es.push({ a: e.a, b: e.b, name: directed ? `${e.a}→${e.b}` : `${e.a}–${e.b}` });
      }
      if (es.length > MAX_LINE_EDGES) fail(`線圖會有 ${es.length} 個節點，太大了（最多 ${MAX_LINE_EDGES}）`);
      const g = newGraph();
      for (const e of es) addV(g, e.name, true);
      if (ctx.lit && G.shape && G.shape.kind === 'petersen') petersenLineHints(G.shape.ns, es);
      for (let i = 0; i < es.length; i++) {
        for (let j = directed ? 0 : i + 1; j < es.length; j++) {
          if (i === j) continue;
          const x = es[i], y = es[j];
          const adjacent = directed
            ? x.b === y.a
            : x.a === y.a || x.a === y.b || x.b === y.a || x.b === y.b;
          if (adjacent) addE(g, x.name, y.name, null, { simple: true });
        }
      }
      return g;
    }

    // line(Petersen) drawn like MathWorld's first embedding: three concentric rings with 5-fold
    // symmetry. Outer ring = the outer-cycle edges (a pentagon), middle ring = the spokes,
    // inner ring = the inner-star edges (a pentagram). Radii measured from that picture.
    function petersenLineHints(ns, es) {
      const deg = Math.PI / 180;
      const at = (r, a) => ({ x: r * Math.cos(a * deg), y: r * Math.sin(a * deg) });
      const key = (a, b) => (a < b ? a + '\u0000' + b : b + '\u0000' + a);
      const spot = new Map();
      for (let i = 0; i < 5; i++) {
        const t = -90 + 72 * i;
        spot.set(key(ns[i], ns[(i + 1) % 5]), at(1, t));                     // outer edge i–(i+1)
        spot.set(key(ns[i], ns[i + 5]), at(0.588, t - 36));                  // spoke between outer edges i-1 and i
        spot.set(key(ns[5 + i], ns[5 + ((i + 2) % 5)]), at(0.295, t + 36));  // inner edge, beside spokes i and i+2
      }
      const group = hintGroup++;
      for (const e of es) {
        const p = spot.get(key(e.a, e.b));
        if (p) out.hints.set(e.name, { ...p, group, scale: 1.6 });
      }
    }

    function operation(name, args, ctx) {
      if (!args.length) fail(`${name}(...) 裡面是空的`);
      if (name === 'union') {
        const g = newGraph();
        for (const a of args) mergeInto(g, a);
        return g;
      }
      if (name === 'join') {
        const g = newGraph();
        for (const a of args) mergeInto(g, a);
        for (let i = 0; i < args.length; i++) {
          for (let j = i + 1; j < args.length; j++) {
            for (const u of args[i].vs) {
              for (const v of args[j].vs) if (u !== v) addE(g, u, v, null, { simple: true });
            }
          }
        }
        return g;
      }
      if (name === 'line') {
        if (args.length !== 1) fail('line(...) 只能放一個圖');
        return lineGraph(args[0], ctx);
      }
      if (name === 'comp') {
        if (args.length !== 1) fail('comp(...) 只能放一個圖');
        const [A] = args;
        const adj = adjacency(A);
        const g = newGraph();
        for (const v of A.vs) addV(g, v, A.gen.has(v));
        addPairs(g, A.vs, (u, v, same) => !same && !adj(u, v));
        return g;
      }
      // products: fold left, so tensor(A, B, C) = tensor(tensor(A, B), C)
      if (args.length < 2) fail(`${name}(...) 至少要兩個圖`);
      return args.slice(1).reduce((acc, b) => product(name, acc, b), args[0]);
    }

    // ---- top level ----
    const top = newGraph();
    for (const ln of lines) {
      if (ln.isDef) continue;
      for (const piece of splitTop(ln.text, ln.start, isSpaceSep)) {
        try {
          mergeInto(top, evalItem(piece, { lit: true, env: null, stack: [] }));
        } catch (e) {
          if (!(e instanceof Fail)) throw e;
          out.errors.push({ line: ln.no, msg: e.message });
        }
      }
    }

    // edges made by generators/operations don't double up edges that exist anyway
    const key = (a, b) => (directed || a < b ? a + '\u0000' + b : b + '\u0000' + a);
    const taken = new Set(top.es.filter((e) => !e.simple).map((e) => key(e.a, e.b)));
    for (const e of top.es) {
      if (e.simple) {
        const k = key(e.a, e.b);
        if (taken.has(k)) continue;
        taken.add(k);
      }
      out.edges.push({ a: e.a, b: e.b, w: e.w, tok: e.tok, seg: e.seg });
    }
    out.nodes = top.vs;
    out.generated = top.gen;
    out.errors.sort((x, y) => x.line - y.line);
    return out;
  }

  root.parseGraph = parseGraph;
  if (typeof module !== 'undefined') module.exports = { parseGraph };
})(typeof window !== 'undefined' ? window : globalThis);
