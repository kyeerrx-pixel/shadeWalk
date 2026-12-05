(function(){
'use strict';
var D = JSON.parse(document.getElementById('data').textContent);
var N = D.nodes, S = D.segs, NN = N.length, NS = S.length;

/* ---------- 기본 지표 ---------- */
var LSTMIN = 99, LSTMAX = -99, lstSum = 0, lstN = 0;
S.forEach(function(s){ if (s.lst != null){ LSTMIN = Math.min(LSTMIN, s.lst); LSTMAX = Math.max(LSTMAX, s.lst); lstSum += s.lst; lstN++; }});
var LSTMED = lstSum / lstN;
var userShade = new Set();              // 사용자가 '그늘 가정'한 구간
function isCool(i){
  var s = S[i];
  return s.tree > 0 || (s.green != null && s.green >= 15) || s['in'] === 1 || userShade.has(i);
}
function heat(i){
  if (isCool(i)) return 0.12;
  var l = S[i].lst == null ? LSTMED : S[i].lst;
  return 0.6 + 0.4 * (l - LSTMIN) / (LSTMAX - LSTMIN);
}

/* ---------- 그래프 ---------- */
var adj = []; for (var i = 0; i < NN; i++) adj.push([]);
S.forEach(function(s, k){ if (s.mc){ adj[s.a].push([s.b, k]); adj[s.b].push([s.a, k]); }});
var mainNodes = []; for (i = 0; i < NN; i++) if (adj[i].length) mainNodes.push(i);

function nearestNode(x, y){
  var best = -1, bd = Infinity;
  for (var j = 0; j < mainNodes.length; j++){
    var n = N[mainNodes[j]], d = (n[0]-x)*(n[0]-x) + (n[1]-y)*(n[1]-y);
    if (d < bd){ bd = d; best = mainNodes[j]; }
  }
  return best;
}

// 쉼터 (같은 위치는 합침)
var shelters = [];
D.shelters.forEach(function(s){
  var f = shelters.find(function(q){ return Math.abs(q.x - s.x) < 1 && Math.abs(q.y - s.y) < 1; });
  if (f){ f.name += ' · ' + s.name; f.type += ' · ' + s.type; }
  else shelters.push({name: s.name, type: s.type, addr: s.addr, x: s.x, y: s.y});
});
shelters.forEach(function(s){ s.node = nearestNode(s.x, s.y); });
var shelterNode = new Set(shelters.map(function(s){ return s.node; }));
var station = {name: '청량리역 방면 (동 남쪽 끝)', x: D.station[0], y: D.station[1]};
station.node = nearestNode(station.x, station.y);

var places = shelters.map(function(s){ return {name: s.name, node: s.node, kind: 'shelter'}; });
places.push({name: station.name, node: station.node, kind: 'station'});

/* ---------- 다익스트라 ---------- */
function Heap(){ this.k = []; this.v = []; }
Heap.prototype.push = function(key, val){
  var k = this.k, v = this.v, i = k.length; k.push(key); v.push(val);
  while (i > 0){ var p = (i - 1) >> 1; if (k[p] <= k[i]) break;
    var t = k[p]; k[p] = k[i]; k[i] = t; t = v[p]; v[p] = v[i]; v[i] = t; i = p; }
};
Heap.prototype.pop = function(){
  var k = this.k, v = this.v, topV = v[0], topK = k[0], lk = k.pop(), lv = v.pop();
  if (k.length){ k[0] = lk; v[0] = lv; var i = 0, n = k.length;
    for (;;){ var l = 2*i+1, r = l+1, m = i;
      if (l < n && k[l] < k[m]) m = l; if (r < n && k[r] < k[m]) m = r;
      if (m === i) break; var t = k[m]; k[m] = k[i]; k[i] = t; t = v[m]; v[m] = v[i]; v[i] = t; i = m; } }
  this.lastKey = topK; return topV;
};
Heap.prototype.size = function(){ return this.k.length; };

function segCost(k, w){ return S[k].len * (1 + w * heat(k)); }
function dijkstra(src, w){
  var dist = new Float64Array(NN).fill(Infinity), via = new Int32Array(NN).fill(-1);
  var h = new Heap(); dist[src] = 0; h.push(0, src);
  while (h.size()){
    var u = h.pop(), du = h.lastKey; if (du > dist[u]) continue;
    var a = adj[u];
    for (var j = 0; j < a.length; j++){
      var v = a[j][0], k = a[j][1], nd = du + segCost(k, w);
      if (nd < dist[v]){ dist[v] = nd; via[v] = k; h.push(nd, v); }
    }
  }
  return {dist: dist, via: via, src: src};
}
// 트리에서 node -> src 방향의 (노드열, 구간열)
function walkToSrc(tree, node){
  var nodes = [node], segs = [], cur = node, guard = 0;
  while (cur !== tree.src && guard++ < 5000){
    var k = tree.via[cur]; if (k < 0) return null;
    segs.push(k); cur = S[k].a === cur ? S[k].b : S[k].a; nodes.push(cur);
  }
  return {nodes: nodes, segs: segs};
}
function route(from, to, w){
  if (from === to) return {nodes: [from], segs: []};
  var t = dijkstra(from, w), p = walkToSrc(t, to);
  if (!p) return null;
  p.nodes.reverse(); p.segs.reverse(); return p;
}
function routeVia(from, to, w){
  var tf = dijkstra(from, w), tt = dijkstra(to, w), best = null, bc = Infinity;
  shelters.forEach(function(s){
    var c = tf.dist[s.node] + tt.dist[s.node];
    if (c < bc){ bc = c; best = s; }
  });
  if (!best) return null;
  var p1 = walkToSrc(tf, best.node), p2 = walkToSrc(tt, best.node);
  if (!p1 || !p2) return null;
  p1.nodes.reverse(); p1.segs.reverse();
  return {nodes: p1.nodes.concat(p2.nodes.slice(1)), segs: p1.segs.concat(p2.segs), via: best};
}

/* ---------- 경로 통계 ---------- */
function stats(p){
  var len = 0, sun = 0, run = 0, maxRun = 0, stretches = [], cur = null, visited = [];
  for (var j = 0; j < p.segs.length; j++){
    var k = p.segs[j], L = S[k].len; len += L;
    if (isCool(k)){ if (cur){ stretches.push(cur); cur = null; } run = 0; }
    else { sun += L; run += L; if (!cur) cur = {len: 0, segs: []}; cur.len += L; cur.segs.push(k); maxRun = Math.max(maxRun, run); }
    var nx = p.nodes[j+1];
    if (shelterNode.has(nx)){ if (cur){ stretches.push(cur); cur = null; } run = 0;
      var sh = shelters.find(function(s){ return s.node === nx; }); if (sh && visited.indexOf(sh) < 0) visited.push(sh); }
  }
  if (cur) stretches.push(cur);
  return {len: len, sun: sun, maxRun: maxRun, stretches: stretches, shelters: visited};
}

/* ---------- 상태 ---------- */
var state = {tab: 'route', from: null, to: null, fromXY: null, toXY: null, speed: 50,
  pick: null, rShort: null, rCool: null, here: null, nearPath: null, sel: null,
  fixView: 'both', flash: null};

/* ---------- 지도 ---------- */
var cv = document.getElementById('map'), ctx = cv.getContext('2d');
var view = {cx: 0, cy: 0, sc: 1}, W = 0, H = 0, DPR = 1;
var bb = [Infinity, Infinity, -Infinity, -Infinity];
N.forEach(function(n){ bb[0] = Math.min(bb[0], n[0]); bb[1] = Math.min(bb[1], n[1]); bb[2] = Math.max(bb[2], n[0]); bb[3] = Math.max(bb[3], n[1]); });
D.bnd.forEach(function(p){ p[0].forEach(function(q){ bb[0] = Math.min(bb[0], q[0]); bb[1] = Math.min(bb[1], q[1]); bb[2] = Math.max(bb[2], q[0]); bb[3] = Math.max(bb[3], q[1]); }); });
function fit(){
  view.cx = (bb[0] + bb[2]) / 2; view.cy = (bb[1] + bb[3]) / 2;
  view.sc = Math.min(W / (bb[2] - bb[0] + 80), H / (bb[3] - bb[1] + 80));
}
function resize(){
  var r = cv.getBoundingClientRect(); DPR = window.devicePixelRatio || 1;
  var first = W === 0; W = r.width; H = r.height;
  cv.width = Math.round(W * DPR); cv.height = Math.round(H * DPR);
  if (first || !view.sc || !isFinite(view.sc)) fit();
  draw();
}
function sx(x){ return (x - view.cx) * view.sc + W / 2; }
function sy(y){ return H / 2 - (y - view.cy) * view.sc; }
function wx(px){ return (px - W / 2) / view.sc + view.cx; }
function wy(py){ return view.cy - (py - H / 2) / view.sc; }

function segPath(k){
  var s = S[k]; ctx.moveTo(sx(N[s.a][0]), sy(N[s.a][1]));
  for (var j = 0; j < s.m.length; j++) ctx.lineTo(sx(s.m[j][0]), sy(s.m[j][1]));
  ctx.lineTo(sx(N[s.b][0]), sy(N[s.b][1]));
}
function polyFill(polys, fill, stroke){
  ctx.beginPath();
  polys.forEach(function(p){ p.forEach(function(r){ r.forEach(function(q, j){ if (j) ctx.lineTo(sx(q[0]), sy(q[1])); else ctx.moveTo(sx(q[0]), sy(q[1])); }); ctx.closePath(); }); });
  if (fill){ ctx.fillStyle = fill; ctx.fill('evenodd'); }
  if (stroke){ ctx.strokeStyle = stroke; ctx.stroke(); }
}
function drawRoute(p, color, width, dash){
  if (!p || !p.segs.length) return;
  ctx.save(); ctx.lineCap = 'round'; ctx.lineJoin = 'round';
  ctx.beginPath(); p.segs.forEach(segPath);
  ctx.strokeStyle = '#fff'; ctx.lineWidth = width + 4; ctx.setLineDash([]); ctx.stroke();
  ctx.beginPath(); p.segs.forEach(segPath);
  ctx.strokeStyle = color; ctx.lineWidth = width; ctx.setLineDash(dash || []); ctx.stroke();
  ctx.restore();
}
function marker(x, y, fill, label, r){
  r = r || 9; var X = sx(x), Y = sy(y);
  ctx.beginPath(); ctx.arc(X, Y, r, 0, Math.PI * 2); ctx.fillStyle = fill; ctx.fill();
  ctx.lineWidth = 3; ctx.strokeStyle = '#fff'; ctx.stroke();
  if (label){ ctx.font = '700 14px ' + getComputedStyle(document.body).fontFamily; ctx.lineWidth = 4; ctx.strokeStyle = '#fff';
    ctx.strokeText(label, X + r + 4, Y + 5); ctx.fillStyle = '#1f2421'; ctx.fillText(label, X + r + 4, Y + 5); }
}
function pin(x, y, fill, txt){
  var X = sx(x), Y = sy(y);
  ctx.beginPath(); ctx.moveTo(X, Y); ctx.arc(X, Y - 22, 13, Math.PI * 0.75, Math.PI * 2.25); ctx.closePath();
  ctx.fillStyle = fill; ctx.fill(); ctx.lineWidth = 2.5; ctx.strokeStyle = '#fff'; ctx.stroke();
  ctx.fillStyle = '#fff'; ctx.font = '800 13px sans-serif'; ctx.textAlign = 'center'; ctx.fillText(txt, X, Y - 18); ctx.textAlign = 'left';
}

// 고칠 길: 점수 & 땡볕
var fix = {score: new Float64Array(NS), rankOK: new Uint8Array(NS), top: new Uint8Array(NS), unav: new Float64Array(NS), base: null, cur: null};
function scoreColor(t){ // 0..1 -> 노랑→빨강
  var a = [255, 230, 160], b = [180, 20, 40];
  return 'rgb(' + [0,1,2].map(function(i){ return Math.round(a[i] + (b[i] - a[i]) * t); }).join(',') + ')';
}

function draw(){
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  ctx.clearRect(0, 0, W, H);
  ctx.fillStyle = '#efeadf'; ctx.fillRect(0, 0, W, H);
  polyFill(D.bnd, '#faf7f0', null);
  polyFill(D.forest, '#cfe3c8', null);
  polyFill(D.parks, '#b7dbb9', null);
  ctx.save(); ctx.lineWidth = 2; ctx.setLineDash([8, 6]); polyFill(D.bnd, null, '#8a8172'); ctx.restore();

  var lw = Math.max(2, Math.min(5, view.sc * 2.2));
  ctx.lineCap = 'round';
  var tab = state.tab;
  if (tab === 'fix'){
    // 배경
    ctx.beginPath(); for (var k = 0; k < NS; k++) segPath(k);
    ctx.strokeStyle = '#d6cfbf'; ctx.lineWidth = lw; ctx.stroke();
    var mode = state.fixView, mx = 0;
    for (k = 0; k < NS; k++) mx = Math.max(mx, fix.unav[k]);
    for (k = 0; k < NS; k++){
      var c = null, wd = lw;
      if (mode === 'score'){ if (fix.rankOK[k]){ c = scoreColor(Math.max(0, (fix.score[k] - fix.cut) / ((fix.max - fix.cut) || 1))); if (fix.top[k]){ wd = lw * 2.2; } else c = 'rgba(0,0,0,0)'; } }
      else if (mode === 'sun'){ if (fix.unav[k] > 0){ c = 'rgba(228,87,46,' + (0.35 + 0.65 * Math.sqrt(fix.unav[k] / mx)) + ')'; wd = lw * 2; } }
      else { if (fix.unav[k] > 0 && fix.top[k]){ c = '#b42318'; wd = lw * 2.8; }
             else if (fix.unav[k] > 0){ c = '#f2a07f'; wd = lw * 1.5; }
             else if (fix.top[k]){ c = '#e9b949'; wd = lw * 1.5; } }
      if (userShade.has(k)){ c = '#2f855a'; wd = lw * 2.8; }
      if (c){ ctx.beginPath(); segPath(k); ctx.strokeStyle = c; ctx.lineWidth = wd; ctx.stroke(); }
    }
    if (state.sel != null){ ctx.save(); ctx.beginPath(); segPath(state.sel); ctx.strokeStyle = '#1d4ed8'; ctx.lineWidth = lw * 4; ctx.globalAlpha = .5; ctx.stroke(); ctx.restore(); }
  } else {
    ctx.beginPath(); for (k = 0; k < NS; k++) if (isCool(k)) segPath(k);
    ctx.strokeStyle = '#7fbf96'; ctx.lineWidth = lw; ctx.stroke();
    ctx.beginPath(); for (k = 0; k < NS; k++) if (!isCool(k)) segPath(k);
    ctx.strokeStyle = '#efb197'; ctx.lineWidth = lw; ctx.stroke();
  }
  if (tab === 'route'){
    drawRoute(state.rShort, '#6b7280', Math.max(4, lw * 1.6), [2, 9]);
    drawRoute(state.rCool, '#1d4ed8', Math.max(5, lw * 2.2));
    if (state.rCool){ // 긴 땡볕 표시
      var st = stats(state.rCool), lim = +el.sunMax.value;
      st.stretches.forEach(function(x){ if (x.len >= lim){ ctx.save(); ctx.beginPath(); x.segs.forEach(segPath); ctx.strokeStyle = '#e4572e'; ctx.lineWidth = Math.max(5, lw * 2.2); ctx.stroke(); ctx.restore(); } });
    }
  }
  if (tab === 'near' && state.nearPath) drawRoute(state.nearPath, '#1d4ed8', Math.max(5, lw * 2.2));
  if (state.flash){ ctx.save(); ctx.beginPath(); state.flash.forEach(segPath); ctx.strokeStyle = '#111'; ctx.lineWidth = Math.max(7, lw * 3); ctx.globalAlpha = .55; ctx.stroke(); ctx.restore(); }

  shelters.forEach(function(s){ marker(s.x, s.y, '#0f766e', view.sc > 0.55 ? s.name.split(' · ')[0] : '', 9); });
  marker(station.x, station.y, '#334155', '청량리역 방면', 8);
  if (tab === 'route'){
    if (state.from != null) pin(N[state.from][0], N[state.from][1], '#15803d', '출');
    if (state.to != null) pin(N[state.to][0], N[state.to][1], '#b42318', '도');
  }
  if (tab === 'near' && state.here != null) pin(N[state.here][0], N[state.here][1], '#1d4ed8', '나');
  // 축척
  var m = 100, px = m * view.sc; ctx.fillStyle = '#1f2421'; ctx.fillRect(W - 24 - px, H - 22, px, 4);
  ctx.font = '600 12px sans-serif'; ctx.textAlign = 'right'; ctx.fillText('100m', W - 24, H - 28); ctx.textAlign = 'left';
}

/* ---------- 지도 조작 ---------- */
var drag = null, moved = false, pointers = new Map(), pinch = null;
cv.addEventListener('pointerdown', function(e){
  cv.setPointerCapture(e.pointerId); pointers.set(e.pointerId, [e.offsetX, e.offsetY]);
  if (pointers.size === 2){ var p = Array.from(pointers.values()); pinch = {d: Math.hypot(p[0][0]-p[1][0], p[0][1]-p[1][1]), sc: view.sc}; drag = null; return; }
  drag = {x: e.offsetX, y: e.offsetY, cx: view.cx, cy: view.cy}; moved = false;
});
cv.addEventListener('pointermove', function(e){
  if (pointers.has(e.pointerId)) pointers.set(e.pointerId, [e.offsetX, e.offsetY]);
  if (pinch && pointers.size === 2){ var p = Array.from(pointers.values()); var d = Math.hypot(p[0][0]-p[1][0], p[0][1]-p[1][1]);
    view.sc = clampSc(pinch.sc * d / pinch.d); draw(); moved = true; return; }
  if (drag){ var dx = e.offsetX - drag.x, dy = e.offsetY - drag.y;
    if (Math.abs(dx) + Math.abs(dy) > 4) moved = true;
    if (moved){ view.cx = drag.cx - dx / view.sc; view.cy = drag.cy + dy / view.sc; draw(); cv.style.cursor = 'grabbing'; }
  } else hover(e);
});
function endPtr(e){
  pointers.delete(e.pointerId); if (pointers.size < 2) pinch = null;
  if (drag && !moved) mapClick(e.offsetX, e.offsetY);
  drag = null; cv.style.cursor = '';
}
cv.addEventListener('pointerup', endPtr);
cv.addEventListener('pointercancel', function(e){ pointers.delete(e.pointerId); drag = null; pinch = null; });
function clampSc(s){ return Math.max(0.15, Math.min(8, s)); }
function zoomAt(f, px, py){
  var x = wx(px), y = wy(py); view.sc = clampSc(view.sc * f);
  view.cx = x - (px - W / 2) / view.sc; view.cy = y + (py - H / 2) / view.sc; draw();
}
cv.addEventListener('wheel', function(e){ e.preventDefault(); zoomAt(e.deltaY < 0 ? 1.2 : 1 / 1.2, e.offsetX, e.offsetY); }, {passive: false});
document.getElementById('zin').onclick = function(){ zoomAt(1.4, W / 2, H / 2); };
document.getElementById('zout').onclick = function(){ zoomAt(1 / 1.4, W / 2, H / 2); };
document.getElementById('zfit').onclick = function(){ fit(); draw(); };
window.addEventListener('resize', resize);

function distSeg(px, py, k){
  var s = S[k], pts = [[sx(N[s.a][0]), sy(N[s.a][1])]];
  s.m.forEach(function(q){ pts.push([sx(q[0]), sy(q[1])]); }); pts.push([sx(N[s.b][0]), sy(N[s.b][1])]);
  var best = Infinity;
  for (var j = 0; j < pts.length - 1; j++){
    var ax = pts[j][0], ay = pts[j][1], bx = pts[j+1][0], by = pts[j+1][1], dx = bx - ax, dy = by - ay;
    var t = ((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy || 1); t = Math.max(0, Math.min(1, t));
    best = Math.min(best, Math.hypot(px - ax - t * dx, py - ay - t * dy));
  }
  return best;
}
function nearestSeg(px, py, tol){
  var b = -1, bd = tol; for (var k = 0; k < NS; k++){ var d = distSeg(px, py, k); if (d < bd){ bd = d; b = k; } } return b;
}
var tip = document.getElementById('tip');
function hover(e){
  if (state.tab !== 'fix'){ tip.style.display = 'none'; return; }
  var k = nearestSeg(e.offsetX, e.offsetY, 10);
  if (k < 0){ tip.style.display = 'none'; return; }
  var s = S[k];
  tip.innerHTML = '<b>구간 #' + s.id + '</b><br>' + (isCool(k) ? '시원한 구간' : '땡볕 구간') +
    (fix.rankOK[k] ? ' · 점수 ' + (fix.score[k] * 100).toFixed(0) : ' · 점수 없음') +
    (fix.unav[k] > 0 ? '<br>피할 수 없는 땡볕 동선 ' + Math.round(fix.unav[k]) + '개' : '');
  tip.style.display = 'block'; tip.style.left = (e.offsetX + 14) + 'px'; tip.style.top = (e.offsetY + 14) + 'px';
}
cv.addEventListener('pointerleave', function(){ tip.style.display = 'none'; });

function mapClick(px, py){
  var x = wx(px), y = wy(py);
  if (state.tab === 'route'){
    var n = nearestNode(x, y);
    var which = state.pick || (state.from == null ? 'from' : (state.to == null ? 'to' : 'to'));
    if (which === 'from'){ state.from = n; el.qFrom.value = MAPLBL; }
    else { state.to = n; el.qTo.value = MAPLBL; }
    setPick(null); updateRoute();
  } else if (state.tab === 'near'){
    state.here = nearestNode(x, y); el.qHere.value = MAPLBL; setPickHere(false); updateNear();
  } else if (state.tab === 'fix'){
    var k = nearestSeg(px, py, 12);
    state.sel = k >= 0 ? k : null; renderDetail(); draw();
  }
}

/* ---------- UI 요소 ---------- */
var el = {};
['qFrom','qTo','qHere','sgFrom','sgTo','sgHere','pickFrom','pickTo','swap','wHeat','wHeatV','viaShelter','sunMax','sunMaxV','routeOut',
 'pickHere','geoBtn','nearOut','wE','wD','wV','wEV','wDV','wVV','topPct','topPctV','fixSummary','topList','segDetail','legend','hint']
 .forEach(function(id){ el[id] = document.getElementById(id); });

/* ---------- 장소·주소 검색 (파일 안의 사전만 사용) ---------- */
var MAPLBL = '📍 지도에서 고른 곳';
function norm(t){ return String(t || '').replace(/서울특별시|서울시|동대문구|\(청량리동\)|청량리동/g, '').replace(/[\s·().,]/g, '').toLowerCase(); }
var GAZ = [];
places.forEach(function(p){
  var sh = shelters.find(function(s){ return s.node === p.node; });
  var keys = p.name.split(' · ').map(norm).concat([norm(p.name)]);
  if (sh && sh.addr) keys.push(norm(sh.addr));
  if (p.kind === 'station') keys.push(norm('청량리역'));
  GAZ.push({n: p.name, k: p.kind, node: p.node, sub: p.kind === 'shelter' ? '무더위쉼터 · ' + (sh && sh.addr ? sh.addr.replace('서울특별시 동대문구 ', '') : '') : '동 경계에서 역과 가장 가까운 지점', keys: keys});
});
var ROADS = {};
D.gaz.forEach(function(g){
  var sub = g.k === 'addr' ? '도로명주소' : g.k === 'park' ? '공원' : '주요 장소 · ' + g.addr;
  var it = {n: g.n, k: g.k, x: g.x, y: g.y, sub: sub, keys: [norm(g.n)].concat((g.al || []).map(norm)), road: g.road, num: g.num, subn: g.sub};
  if (g.k === 'poi') it.keys.push(norm(g.addr));
  GAZ.push(it);
  if (g.k === 'addr'){ (ROADS[norm(g.road)] = ROADS[norm(g.road)] || []).push(it); }
});
var KIND_ORDER = {shelter: 0, station: 0, poi: 1, park: 2, addr: 3};
function searchPlaces(q){
  var nq = norm(q); if (!nq) return null;
  var out = [], seen = new Set();
  GAZ.forEach(function(it){
    var best = 0;
    it.keys.forEach(function(k){
      if (!k) return;
      if (k === nq) best = Math.max(best, 100);
      else if (k.indexOf(nq) === 0) best = Math.max(best, 80);
      else if (k.indexOf(nq) > 0) best = Math.max(best, nq.length >= 2 ? 60 : 0);
      else if (k.length >= 3 && nq.indexOf(k) >= 0) best = Math.max(best, 45);
    });
    if (best) out.push({it: it, sc: best});
  });
  // 도로명 + 번지: 정확히 없으면 같은 도로의 가장 가까운 번지
  var m = nq.match(/^(.+(?:로|길))(\d+)(?:-(\d+))?$/);
  if (m && !out.some(function(o){ return o.sc === 100; })){
    var list = ROADS[m[1]], n = +m[2];
    if (list && list.length){
      var near = list.slice().sort(function(a, b){
        var da = Math.abs(a.num - n) + ((a.num - n) % 2 ? 0.5 : 0), db = Math.abs(b.num - n) + ((b.num - n) % 2 ? 0.5 : 0);
        return da - db || a.subn - b.subn; })[0];
      var hasPrefix = out.some(function(o){ return o.it.k === 'addr' && o.sc >= 80; });
      var far = Math.abs(near.num - n) > 20;
      out.push({it: {n: m[1] + ' ' + m[2] + (m[3] ? '-' + m[3] : '') + ' 부근', k: 'addr', x: near.x, y: near.y,
        sub: '자료에 있는 가장 가까운 번지: ' + near.n + (far ? ' (번지 차이가 커서 위치가 부정확할 수 있어요)' : '')}, sc: hasPrefix ? 70 : 90});
    }
  }
  var qRoad = m ? m[1] : null;
  function roadRank(it){ return it.road && qRoad && norm(it.road) === qRoad ? 0 : 1; }
  out.sort(function(a, b){ return b.sc - a.sc || KIND_ORDER[a.it.k] - KIND_ORDER[b.it.k] || roadRank(a.it) - roadRank(b.it) ||
    String(a.it.road || '').localeCompare(String(b.it.road || '')) || ((a.it.num || 0) - (b.it.num || 0)) || ((a.it.subn || 0) - (b.it.subn || 0)); });
  var res = [];
  out.forEach(function(o){ if (!seen.has(o.it.n) && res.length < 8){ seen.add(o.it.n); res.push(o.it); } });
  return res;
}
function icon(k){ return {shelter: '🏠', station: '🚉', poi: '🏛', park: '🌳', addr: '📮'}[k] || '📍'; }
function makeCombo(input, ul, onPick){
  var items = [], act = -1;
  function render(){
    var q = input.value === MAPLBL ? '' : input.value, res = searchPlaces(q), h = '';
    if (res === null){
      items = GAZ.filter(function(it){ return it.k !== 'addr'; }).sort(function(x, y){ return KIND_ORDER[x.k] - KIND_ORDER[y.k]; });
      h = '<li class="grp">자주 찾는 곳</li>';
    } else items = res;
    if (!items.length){
      h = '<li class="none">찾지 못했어요. 청량리동 안의 쉼터·공원·주요 장소 이름이나 도로명주소(예: 홍릉로 48)로 찾아 보세요. 지도에서 직접 눌러도 돼요.</li>';
    } else items.forEach(function(it, i){ h += '<li data-i="' + i + '"' + (i === act ? ' class="act"' : '') + '>' + icon(it.k) + ' <b>' + esc(it.n) + '</b><small>' + esc(it.sub || '') + '</small></li>'; });
    ul.innerHTML = h; ul.classList.add('on');
    ul.querySelectorAll('li[data-i]').forEach(function(li){
      li.onmousedown = function(e){ e.preventDefault(); pick(+li.dataset.i); }; });
  }
  function pick(i){
    var it = items[i]; if (!it) return;
    var node = it.node != null ? it.node : nearestNode(it.x, it.y);
    input.value = it.n; ul.classList.remove('on'); act = -1; input.blur();
    onPick(node, it);
  }
  input.addEventListener('focus', function(){ act = -1; if (input.value === MAPLBL) input.select(); render(); });
  input.addEventListener('input', function(){ act = -1; render(); });
  input.addEventListener('blur', function(){ setTimeout(function(){ ul.classList.remove('on'); }, 120); });
  input.addEventListener('keydown', function(e){
    if (e.key === 'ArrowDown'){ e.preventDefault(); act = Math.min(items.length - 1, act + 1); render(); }
    else if (e.key === 'ArrowUp'){ e.preventDefault(); act = Math.max(0, act - 1); render(); }
    else if (e.key === 'Enter'){ e.preventDefault(); pick(act >= 0 ? act : 0); }
    else if (e.key === 'Escape'){ ul.classList.remove('on'); input.blur(); }
  });
  return {render: render, pick: pick};
}
function esc(t){ return String(t).replace(/[&<>"]/g, function(c){ return {'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]; }); }
function showNode(n){
  var x = N[n][0], y = N[n][1], px = sx(x), py = sy(y);
  if (px < 40 || px > W - 40 || py < 40 || py > H - 40){ view.cx = x; view.cy = y; }
}
var cbFrom = makeCombo(el.qFrom, el.sgFrom, function(n){ state.from = n; setPick(null); showNode(n); updateRoute(); });
var cbTo = makeCombo(el.qTo, el.sgTo, function(n){ state.to = n; setPick(null); showNode(n); updateRoute(); });
var cbHere = makeCombo(el.qHere, el.sgHere, function(n){ state.here = n; setPickHere(false); showNode(n); updateNear(); });
el.pickFrom.onclick = function(){ setPick(state.pick === 'from' ? null : 'from'); };
el.pickTo.onclick = function(){ setPick(state.pick === 'to' ? null : 'to'); };
el.swap.onclick = function(){ var t = state.from; state.from = state.to; state.to = t; var v = el.qFrom.value; el.qFrom.value = el.qTo.value; el.qTo.value = v; updateRoute(); };
function hint(t){ el.hint.textContent = t || ''; el.hint.classList.toggle('on', !!t); }
function setPick(w){
  state.pick = w; cv.classList.toggle('pick', !!w);
  el.pickFrom.classList.toggle('on', w === 'from'); el.pickTo.classList.toggle('on', w === 'to');
  el.pickFrom.textContent = w === 'from' ? '지도를 누르세요 ✕' : '📍 지도에서 고르기';
  el.pickTo.textContent = w === 'to' ? '지도를 누르세요 ✕' : '📍 지도에서 고르기';
  hint(w === 'from' ? '지도에서 출발지를 누르세요' : w === 'to' ? '지도에서 도착지를 누르세요' : '');
}
var HEATLBL = ['끔(최단)', '아주 약하게', '약하게', '약하게', '조금', '보통', '조금 강하게', '강하게', '강하게', '아주 강하게', '최대'];
el.wHeat.oninput = function(){ el.wHeatV.textContent = HEATLBL[+this.value]; updateRoute(); };
el.sunMax.oninput = function(){ el.sunMaxV.textContent = this.value + 'm'; updateRoute(); scheduleFix(true); };
el.viaShelter.onchange = updateRoute;
document.querySelectorAll('#speedSeg button').forEach(function(b){ b.onclick = function(){
  document.querySelectorAll('#speedSeg button').forEach(function(x){ x.classList.remove('on'); }); b.classList.add('on');
  state.speed = +b.dataset.v; updateRoute(); updateNear(); }; });

function fmtM(m){ return m >= 1000 ? (m / 1000).toFixed(2) + 'km' : Math.round(m) + 'm'; }
function fmtMin(m){ var t = m / state.speed; return t < 1 ? '1분 미만' : Math.round(t) + '분'; }

function card(title, color, st, best, dash){
  return '<div class="card' + (best ? ' best' : '') + '"><h4><span class="swatch" style="background:' + color + (dash ? ';background:repeating-linear-gradient(90deg,' + color + ' 0 4px,transparent 4px 8px)' : '') + '"></span>' + title + '</h4>' +
    '<div class="big">' + fmtMin(st.len) + '</div><dl>' +
    '<dt>거리</dt><dd>' + fmtM(st.len) + '</dd>' +
    '<dt>땡볕 길이</dt><dd>' + fmtM(st.sun) + '</dd>' +
    '<dt>땡볕 비율</dt><dd>' + (st.len ? Math.round(st.sun / st.len * 100) : 0) + '%</dd>' +
    '<dt>최장 연속 땡볕</dt><dd>' + fmtM(st.maxRun) + '</dd>' +
    '<dt>지나는 쉼터</dt><dd>' + st.shelters.length + '곳</dd></dl></div>';
}

function updateRoute(){
  if (state.from == null || state.to == null){
    state.rShort = state.rCool = null;
    el.routeOut.innerHTML = '<div class="empty">' + (state.from == null ? '출발지' : '도착지') + '를 정해 주세요.</div>'; draw(); return;
  }
  if (state.from === state.to){ state.rShort = state.rCool = null; el.routeOut.innerHTML = '<div class="empty">출발지와 도착지가 같아요.</div>'; draw(); return; }
  var w = +el.wHeat.value, via = el.viaShelter.checked;
  var rs = via ? routeVia(state.from, state.to, 0) : route(state.from, state.to, 0);
  var rc = via ? routeVia(state.from, state.to, w) : route(state.from, state.to, w);
  state.rShort = rs; state.rCool = rc;
  if (!rs || !rc){ el.routeOut.innerHTML = '<div class="empty">이 두 지점을 잇는 길을 찾지 못했어요. 다른 곳을 골라 주세요.</div>'; draw(); return; }
  var a = stats(rs), b = stats(rc), lim = +el.sunMax.value;
  var same = rs.segs.join() === rc.segs.join();
  var h = '<div class="cards">' + card('가장 짧은 길', '#6b7280', a, false, true) + card('쉼길 (추천)', '#1d4ed8', b, true) + '</div>';
  var dSun = a.sun - b.sun, dT = (b.len - a.len) / state.speed;
  if (w === 0) h += '<div class="summary">땡볕 피하기 강도가 0이라 가장 짧은 길과 같아요. 강도를 올려 보세요.</div>';
  else if (same) h += '<div class="summary">이 구간은 가장 짧은 길이 이미 가장 덜 뜨거운 길이에요.</div>';
  else h += '<div class="summary">쉼길로 가면 땡볕을 <b>' + fmtM(Math.max(0, dSun)) + '</b> 덜 걷고, 시간은 <b>' + (dT < 0.5 ? '거의 같아요' : '약 ' + Math.round(dT) + '분 더') + '</b> 걸려요.' +
    (via && rc.via ? '<br>중간에 <b>' + rc.via.name.split(' · ')[0] + '</b>에서 쉬어 가요.' : '') + '</div>';
  var long = b.stretches.filter(function(x){ return x.len >= lim; });
  if (long.length){
    h += '<div class="summary bad"><b>⚠ 쉼길에서도 ' + lim + 'm 넘게 땡볕이 이어지는 곳이 ' + long.length + '군데 있어요.</b><br>그늘이 없어 피할 수 없는 구간이에요. 양산·물을 챙기고, 지도에서 빨간 부분을 확인하세요.' +
      '<ul class="warnlist">' + long.map(function(x, i){ return '<li data-i="' + i + '">연속 땡볕 ' + fmtM(x.len) + ' (약 ' + fmtMin(x.len) + ') — 지도에서 보기</li>'; }).join('') + '</ul>' +
      '<button class="btn ghost sm" id="toFix" style="margin-top:6px">이 구간을 고칠 길에서 보기 →</button></div>';
  } else h += '<p class="note">쉼길에는 ' + lim + 'm 넘게 이어지는 땡볕이 없어요.</p>';
  h += '<p class="note">초록 길 = 가로수·녹지가 있는 시원한 구간, 주황 길 = 땡볕 구간 (추정). 실제 그늘과 다를 수 있어요.</p>';
  el.routeOut.innerHTML = h;
  el.routeOut.querySelectorAll('.warnlist li').forEach(function(li){ li.onclick = function(){ var x = long[+li.dataset.i]; focusSegs(x.segs); }; });
  var tf = document.getElementById('toFix'); if (tf) tf.onclick = function(){ var k = long[0].segs[Math.floor(long[0].segs.length / 2)]; switchTab('fix'); state.sel = k; renderDetail(); focusSegs([k]); };
  draw();
}
function focusSegs(ks){
  var x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  ks.forEach(function(k){ [S[k].a, S[k].b].forEach(function(n){ x0 = Math.min(x0, N[n][0]); x1 = Math.max(x1, N[n][0]); y0 = Math.min(y0, N[n][1]); y1 = Math.max(y1, N[n][1]); }); });
  view.cx = (x0 + x1) / 2; view.cy = (y0 + y1) / 2;
  view.sc = clampSc(Math.min(W / (x1 - x0 + 200), H / (y1 - y0 + 200), 2.5));
  state.flash = ks; draw();
  clearTimeout(focusSegs.t); focusSegs.t = setTimeout(function(){ state.flash = null; draw(); }, 1800);
}

/* ---------- 가까운 쉼터 ---------- */
function setPickHere(on){ state.pick = on ? 'here' : null; cv.classList.toggle('pick', on); hint(on ? '지도에서 지금 있는 곳을 누르세요' : ''); }
el.pickHere.onclick = function(){ setPickHere(true); };
el.geoBtn.onclick = function(){
  if (!navigator.geolocation){ el.nearOut.innerHTML = '<div class="empty">이 브라우저는 위치 기능을 지원하지 않아요. 지도에서 찍어 주세요.</div>'; return; }
  el.nearOut.innerHTML = '<div class="empty">위치를 찾는 중…</div>';
  navigator.geolocation.getCurrentPosition(function(p){
    var lo = p.coords.longitude, la = p.coords.latitude, A = D.aff;
    var x = A[0][0] * lo + A[0][1] * la + A[0][2] - D.X0, y = A[1][0] * lo + A[1][1] * la + A[1][2] - D.Y0;
    if (x < bb[0] - 300 || x > bb[2] + 300 || y < bb[1] - 300 || y > bb[3] + 300){
      el.nearOut.innerHTML = '<div class="empty">지금 위치가 청량리동 밖이에요. 지도에서 직접 찍어 주세요.</div>'; return; }
    state.here = nearestNode(x, y); updateNear();
  }, function(){ el.nearOut.innerHTML = '<div class="empty">위치 권한이 없어요. 지도에서 직접 찍어 주세요.</div>'; }, {timeout: 8000});
};
function updateNear(){
  if (state.here == null) return;
  var t = dijkstra(state.here, 0), wq = dijkstra(state.here, 6);
  var list = shelters.map(function(s){
    var p = walkToSrc(wq, s.node); if (p){ p.nodes.reverse(); p.segs.reverse(); }
    return {s: s, d: t.dist[s.node], p: p, st: p ? stats(p) : null};
  }).filter(function(x){ return isFinite(x.d); }).sort(function(a, b){ return a.d - b.d; });
  if (!list.length){ el.nearOut.innerHTML = '<div class="empty">걸어서 갈 수 있는 쉼터를 찾지 못했어요.</div>'; return; }
  state.nearPath = list[0].p;
  var h = '<h3>가까운 순서</h3><ul class="list">';
  list.forEach(function(x, i){
    h += '<li data-i="' + i + '"' + (i === 0 ? ' class="first"' : '') + '><div><b>' + x.s.name + '</b><br><span class="chip">' + x.s.type.split(' · ')[0] + '</span> ' +
      (x.st ? '<span class="chip ' + (x.st.sun / Math.max(1, x.st.len) > .5 ? 'sun' : 'cool') + '">쉼길 땡볕 ' + Math.round(x.st.sun / Math.max(1, x.st.len) * 100) + '%</span>' : '') +
      '<br><span class="muted">' + (x.s.addr || '') + '</span></div><div class="t">' + fmtMin(x.st ? x.st.len : x.d) + '<br><span class="muted" style="font-size:14px;font-weight:600">' + fmtM(x.st ? x.st.len : x.d) + '</span></div></li>';
  });
  h += '</ul>';
  if (list[0].d > 400) h += '<div class="summary bad">가장 가까운 쉼터도 걸어서 ' + fmtM(list[0].d) + ' 떨어져 있어요. 연구에서 쓴 기준(400m)보다 멀어 쉼터 추가가 필요한 지역이에요.</div>';
  el.nearOut.innerHTML = h;
  el.nearOut.querySelectorAll('.list li').forEach(function(li){ li.onclick = function(){
    state.nearPath = list[+li.dataset.i].p;
    el.nearOut.querySelectorAll('.list li').forEach(function(x){ x.classList.remove('first'); }); li.classList.add('first'); draw(); }; });
  draw();
}

/* ---------- 고칠 길 ---------- */
function weights(){ var e = +el.wE.value, d = +el.wD.value, v = +el.wV.value, t = e + d + v || 1; return [e / t, d / t, v / t]; }
function computeScore(){
  var w = weights(); el.wEV.textContent = Math.round(w[0] * 100) + '%'; el.wDV.textContent = Math.round(w[1] * 100) + '%'; el.wVV.textContent = Math.round(w[2] * 100) + '%';
  var arr = [];
  for (var k = 0; k < NS; k++){
    var s = S[k];
    if (s.E == null || s.D == null || s.V == null){ fix.rankOK[k] = 0; fix.score[k] = 0; continue; }
    // 사용자가 그늘을 가정한 구간은 환경 부족도를 낮춘다
    var E = userShade.has(k) ? Math.max(0, s.E - ((s.T || 0) + (s.G || 0)) / 4) : s.E;
    fix.rankOK[k] = 1; fix.score[k] = w[0] * E + w[1] * s.D + w[2] * s.V; arr.push(fix.score[k]);
  }
  arr.sort(function(a, b){ return b - a; });
  var pct = +el.topPct.value / 100, cut = arr[Math.max(0, Math.ceil(arr.length * pct) - 1)];
  for (k = 0; k < NS; k++) fix.top[k] = fix.rankOK[k] && fix.score[k] >= cut ? 1 : 0;
  fix.cut = cut; fix.max = arr[0] || 1;
}
var DEST_W = 8;
function computeUnavoidable(){
  var lim = +el.sunMax.value, unav = new Float64Array(NS), total = 0, totalLen = 0;
  var dests = places.map(function(p){ return p.node; });
  dests.forEach(function(dn){
    var t = dijkstra(dn, DEST_W);
    // 각 노드에서 목적지까지: 트리를 따라가며 연속 땡볕 계산. 메모이제이션 없이 단순 순회 (노드 1,200개)
    for (var j = 0; j < mainNodes.length; j++){
      var o = mainNodes[j]; if (o === dn) continue;
      var p = walkToSrc(t, o); if (!p) continue;
      var st = stats(p);
      st.stretches.forEach(function(x){ if (x.len >= lim){ total++; totalLen += x.len; x.segs.forEach(function(k){ unav[k] += 1; }); } });
    }
  });
  // 동선 수로 환산 (목적지 수 × 출발점 수 대비)
  fix.unav = unav;
  return {count: total, len: totalLen};
}
var fixTimer = null;
function scheduleFix(resetBase){
  clearTimeout(fixTimer);
  fixTimer = setTimeout(function(){ if (resetBase) fix.base = null; refreshFix(); }, 60);
}
function refreshFix(){
  computeScore();
  if (!fix.base){ var saved = new Set(userShade); userShade.clear(); fix.base = computeUnavoidable(); saved.forEach(function(k){ userShade.add(k); }); }
  fix.cur = computeUnavoidable();
  var nShade = userShade.size;
  var h = '<div class="summary' + (fix.cur.count ? ' bad' : '') + '">동네 모든 지점에서 쉼터·역 방면까지 그늘 우선으로 걸어도, <b>' + el.sunMax.value + 'm 넘게 땡볕이 이어지는 동선이 ' + fix.cur.count.toLocaleString() + '개</b> 있어요.';
  if (nShade){
    var red = fix.base.count ? Math.round((1 - fix.cur.count / fix.base.count) * 100) : 0;
    h += '<br>그늘을 가정한 구간 <b>' + nShade + '개</b> → 처음 ' + fix.base.count.toLocaleString() + '개에서 <b>' + red + '% 감소</b>.' +
      ' <button class="btn ghost sm" id="clearShade" style="margin-top:6px">가정 모두 지우기</button>';
  } else h += '<br><span class="muted">구간을 눌러 "그늘 만들기"를 하면 이 숫자가 어떻게 줄어드는지 볼 수 있어요.</span>';
  h += '</div>';
  el.fixSummary.innerHTML = h;
  var cs = document.getElementById('clearShade'); if (cs) cs.onclick = function(){ userShade.clear(); refreshFix(); renderDetail(); if (state.rCool) updateRoute(); };
  // 최우선 후보: 피할 수 없는 땡볕 & 상위 점수, 점수×log(동선) 순
  var cand = [];
  for (var k = 0; k < NS; k++) if (fix.unav[k] > 0 && fix.top[k] && !userShade.has(k)) cand.push(k);
  cand.sort(function(a, b){ return (fix.score[b] * Math.log(1 + fix.unav[b])) - (fix.score[a] * Math.log(1 + fix.unav[a])); });
  // 인접 구간 중복을 줄이기 위해 같은 링크(seg_id 앞부분)는 하나만
  var seen = new Set(), top = [];
  cand.forEach(function(k){ if (top.length < 8 && !seen.has(S[k].a) && !seen.has(S[k].b)){ top.push(k);
    // 이웃 구간(2단계)까지 같은 후보로 묶음
    [S[k].a, S[k].b].forEach(function(n){ seen.add(n); adj[n].forEach(function(e){ seen.add(e[0]); }); }); } });
  el.topList.innerHTML = top.length ? top.map(function(k){ var r = recommend(k);
    return '<li data-k="' + k + '"><span><b>' + r.icon + ' ' + r.title + '</b><br><span class="muted">' + S[k].id + ' · 땡볕 동선 ' + Math.round(fix.unav[k]) + '개</span></span><span class="chip sun">' + (fix.score[k] * 100).toFixed(0) + '점</span></li>'; }).join('')
    : '<li style="grid-template-columns:1fr"><span class="muted">현재 조건에서 겹치는 구간이 없어요. 상위 %나 땡볕 기준을 조절해 보세요.</span></li>';
  el.topList.querySelectorAll('li[data-k]').forEach(function(li){ li.onclick = function(){ state.sel = +li.dataset.k; renderDetail(); focusSegs([state.sel]); }; });
  renderDetail(); draw(); legend();
}
function recommend(k){
  var s = S[k];
  if (s.cw) return {icon: '⛱', title: '횡단보도 그늘막 설치', why: '신호를 기다리는 횡단 지점인데 그늘이 없어요.', check: '대기 공간 폭, 폭염 시간대 해 방향'};
  if ((s.sh != null && s.sh > 400) && (s.V || 0) >= 0.5) return {icon: '🏠', title: '무더위쉼터 지정·개방', why: '고령 주민 비율이 높고 쉼터까지 걸어서 ' + Math.round(s.sh) + 'm로 멀어요.', check: '근처에 개방 가능한 공공시설, 출입 동선'};
  if ((s.D || 0) >= 0.4) return {icon: '🌳', title: '가로수 보식 (연속 그늘)', why: '이용 수요가 높은 보행축인데 가로수 그늘이 끊겨요.', check: '보도 폭, 식재 공간, 지하 매설물'};
  if (s.sh != null && s.sh > 400) return {icon: '🏠', title: '무더위쉼터 지정·개방', why: '쉼터까지 걸어서 ' + Math.round(s.sh) + 'm로 멀어요.', check: '근처 공공시설 개방 가능 여부'};
  return {icon: '🌳', title: '가로수 보식 · 소형 그늘 시설', why: '그늘 없이 땡볕이 길게 이어지는 구간이에요.', check: '보도 폭과 설치 가능 공간'};
}
function kvRow(label, v, max, txt){ var p = v == null ? 0 : Math.max(0, Math.min(1, v / max)); return '<span>' + label + '</span><div class="bar"><i style="width:' + (p * 100) + '%"></i></div><span>' + txt + '</span>'; }
function renderDetail(){
  var k = state.sel;
  if (k == null || state.tab !== 'fix'){ el.segDetail.innerHTML = state.tab === 'fix' ? '<div class="empty">지도에서 구간을 누르면 자세한 정보가 나와요.</div>' : ''; return; }
  var s = S[k], r = recommend(k), cool = isCool(k);
  var h = '<h3>선택한 구간 · #' + s.id + '</h3>' +
    '<div class="row" style="flex-wrap:wrap;gap:6px">' + (cool ? '<span class="chip cool">시원한 구간' + (userShade.has(k) ? ' (가정)' : '') + '</span>' : '<span class="chip sun">땡볕 구간</span>') +
    '<span class="chip">' + D.types[s.t] + '</span>' + (s.n10 != null ? '<span class="chip">4개 시나리오 중 ' + s.n10 + '개에서 상위 10%</span>' : '') + (s.cw ? '<span class="chip">횡단보도</span>' : '') + '</div>' +
    '<div class="kv" style="margin-top:10px">' +
    kvRow('종합 점수', fix.rankOK[k] ? fix.score[k] : null, 1, fix.rankOK[k] ? (fix.score[k] * 100).toFixed(0) + '점' : '없음') +
    kvRow('환경 (E)', s.E, 1, s.E == null ? '-' : (s.E * 100).toFixed(0)) +
    kvRow('효율성 (D)', s.D, 1, s.D == null ? '결측' : (s.D * 100).toFixed(0)) +
    kvRow('형평성 (V)', s.V, 1, s.V == null ? '-' : (s.V * 100).toFixed(0)) +
    '</div><div class="kv" style="margin-top:10px">' +
    kvRow('10m 내 가로수', s.tree, 10, s.tree + '그루') +
    kvRow('20m 내 녹지', s.green, 100, (s.green || 0) + '%') +
    kvRow('지표면온도', s.lst == null ? null : s.lst - LSTMIN, LSTMAX - LSTMIN, s.lst == null ? '없음' : s.lst + '℃') +
    kvRow('쉼터까지', s.sh, 1000, s.sh == null ? '-' : Math.round(s.sh) + 'm') +
    kvRow('65세 이상', s.old, 60, s.old == null ? '-' : s.old + '%') +
    kvRow('생활인구', s.pop, 4300, s.pop == null ? '결측' : Math.round(s.pop).toLocaleString() + '명') +
    '</div>' +
    (fix.unav[k] > 0 ? '<p class="muted">그늘을 최대한 찾아 걸어도 이 구간을 지나며 ' + el.sunMax.value + 'm 넘게 땡볕을 걷는 동선이 <b>' + Math.round(fix.unav[k]) + '개</b> 있어요.</p>' : '') +
    '<div class="sol">추천 개선안<br><b>' + r.icon + ' ' + r.title + '</b><br><span class="muted">' + r.why + '<br>현장 확인: ' + r.check + '</span></div>';
  if (!(S[k].tree > 0 || (S[k].green != null && S[k].green >= 15) || S[k]['in'] === 1))
    h += '<button class="btn full" id="shadeBtn" style="margin-top:12px">' + (userShade.has(k) ? '그늘 가정 취소하기' : '🌳 여기에 그늘이 생긴다면? (가정해 보기)') + '</button>' +
      '<p class="note">그늘막이나 가로수를 설치했다고 가정하면, 길 찾기 결과와 위의 땡볕 동선 수가 다시 계산돼요.</p>';
  el.segDetail.innerHTML = h;
  var sb = document.getElementById('shadeBtn');
  if (sb) sb.onclick = function(){
    if (userShade.has(k)) userShade.delete(k); else userShade.add(k);
    sb.disabled = true; sb.textContent = '다시 계산하는 중…';
    setTimeout(function(){ refreshFix(); if (state.from != null && state.to != null) updateRoute(); }, 20);
  };
}
['wE','wD','wV'].forEach(function(id){ el[id].oninput = function(){ document.querySelectorAll('#presetSeg button').forEach(function(x){ x.classList.remove('on'); }); quickScore(); }; });
el.topPct.oninput = function(){ el.topPctV.textContent = this.value + '%'; quickScore(); };
function quickScore(){ clearTimeout(quickScore.t); quickScore.t = setTimeout(refreshFix, 40); computeScore(); draw(); }
document.querySelectorAll('#presetSeg button').forEach(function(b){ b.onclick = function(){
  var p = b.dataset.p.split(',');
  el.wE.value = p[0]; el.wD.value = p[1]; el.wV.value = p[2];
  document.querySelectorAll('#presetSeg button').forEach(function(x){ x.classList.remove('on'); }); b.classList.add('on'); refreshFix(); }; });
document.querySelectorAll('#fixView button').forEach(function(b){ b.onclick = function(){
  document.querySelectorAll('#fixView button').forEach(function(x){ x.classList.remove('on'); }); b.classList.add('on');
  state.fixView = b.dataset.v; draw(); legend(); }; });

/* ---------- 범례 ---------- */
function legend(){
  var L = '';
  function line(c, t, w, dash){ return '<div><span class="swatch" style="height:' + (w || 6) + 'px;background:' + (dash ? 'repeating-linear-gradient(90deg,' + c + ' 0 4px,transparent 4px 8px)' : c) + '"></span>' + t + '</div>'; }
  var common = '<div><span class="dot" style="background:#0f766e"></span>무더위쉼터</div><div><span class="dot" style="background:#334155"></span>청량리역 방면</div>' +
    '<div><span class="swatch" style="height:12px;background:#b7dbb9"></span>공원 · <span class="swatch" style="height:12px;background:#cfe3c8"></span>보전산지</div>';
  if (state.tab === 'fix'){
    if (state.fixView === 'both') L = line('#b42318', '최우선: 피할 수 없는 땡볕 + 취약성 상위', 8) + line('#f2a07f', '피할 수 없는 땡볕') + line('#e9b949', '취약성 상위 ' + el.topPct.value + '%');
    else if (state.fixView === 'score') L = line('linear-gradient(90deg,rgb(255,230,160),rgb(180,20,40))', '취약성 점수 상위 ' + el.topPct.value + '% (낮음→높음)', 8);
    else L = line('#e4572e', '피할 수 없는 땡볕 (진할수록 지나는 동선 많음)', 8);
    L += line('#2f855a', '그늘을 가정한 구간', 8);
  } else {
    L = line('#7fbf96', '시원한 구간 (가로수·녹지, 추정)') + line('#efb197', '땡볕 구간 (추정)');
    if (state.tab === 'route') L += line('#1d4ed8', '쉼길', 7) + line('#6b7280', '가장 짧은 길', 5, true) + line('#e4572e', '피할 수 없는 긴 땡볕', 7);
  }
  el.legend.innerHTML = L + common;
}

/* ---------- 탭 ---------- */
function switchTab(t){
  state.tab = t; setPick(null);
  document.querySelectorAll('nav.tabs button').forEach(function(b){ b.classList.toggle('on', b.dataset.tab === t); });
  document.querySelectorAll('.pane').forEach(function(p){ p.classList.toggle('on', p.id === 'pane-' + t); });
  if (t === 'fix' && !fix.cur){ el.fixSummary.innerHTML = '<div class="summary">동네 전체 동선을 계산하는 중…</div>'; setTimeout(refreshFix, 30); }
  renderDetail(); legend(); draw();
}
document.querySelectorAll('nav.tabs button').forEach(function(b){ b.onclick = function(){ switchTab(b.dataset.tab); }; });

/* ---------- 시작 ---------- */
// 기본 예시: 청량리역 방면 → 시립동대문노인종합복지관
var defTo = places.findIndex(function(p){ return p.name.indexOf('노인종합복지관') >= 0; });
var defFrom = places.length - 1;
el.qFrom.value = places[defFrom].name; el.qTo.value = places[defTo].name;
state.from = places[defFrom].node; state.to = places[defTo].node;
resize(); legend(); updateRoute();

/* ---------- QR 현장 접속: 주소 끝 #qr-q1 ~ #qr-q7 이면 그 지점을 현재 위치로 ---------- */
var QR = [
  {id: 'Q1', name: '왕산로 211 앞 (청량리역 방면 횡단보도)', x: 673.1, y: 182.1},
  {id: 'Q2', name: '왕산로 217~223 (버스정류장·횡단 대기)', x: 693.7, y: 286.1},
  {id: 'Q3', name: '약령시로 147 일대 주거지 골목 입구', x: 785.2, y: 591.6},
  {id: 'Q4', name: '약령시로 133 (홍릉로 28 교차부)', x: 550.2, y: 422.2},
  {id: 'Q5', name: '제기로 131~139 (복지관·경로당 앞)', x: 895.5, y: 887.6},
  {id: 'Q6', name: '회기로 홍릉근린공원 앞 횡단보도', x: 508.2, y: 1202.2},
  {id: 'Q7', name: '제기로17길 39 (서쪽 주거지)', x: 216.7, y: 1027.9}
];
function applyQrHash(){
  var m = (location.hash || '').toLowerCase().match(/^#qr-q([1-7])$/);
  if (!m) return;
  var q = QR[+m[1] - 1];
  switchTab('near');
  state.here = nearestNode(q.x, q.y);
  el.qHere.value = '📍 ' + q.id + ' ' + q.name;
  view.cx = N[state.here][0]; view.cy = N[state.here][1];
  view.sc = clampSc(Math.max(view.sc, 1.2));
  updateNear();
}
applyQrHash();
window.addEventListener('hashchange', applyQrHash);
window.__swg = {state: state, S: S, fix: fix, userShade: userShade, refreshFix: refreshFix, route: route, stats: stats, places: places, switchTab: switchTab, mapClick: mapClick, sx: sx, sy: sy, N: N};
})();
