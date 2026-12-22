"""All sign vectors of 5, 6, 7 edges in general position, built from the Grassmann-Pluecker relations without sampling,
their orbits under numbering and global sign, and the classes of tau; compared with data/classes.json. Exact (integers)."""
import itertools, time
import numpy as np
from volume_tools import *
t0 = time.time(); T5 = list(C(range(5), 3)); allowed = {}; five = []
for s in itertools.product((1, -1), repeat=10):
    e = dict(zip(T5, s)); f = lambda *q: psgn(q)*e[tuple(sorted(q))]; ok = True
    for a in range(5):
        b, c, d, g = [i for i in range(5) if i != a]
        if len({f(a,b,c)*f(a,d,g), -f(a,b,d)*f(a,c,g), f(a,b,g)*f(a,c,d)}) == 1: ok = False; break
    if ok: five.append(e); allowed.setdefault(tuple(e[q] for q in T5 if 4 not in q), set()).add(tuple(e[q] for q in T5 if 4 in q))
def extend(e, n):
    pairs = [(i, j) for j in range(n) for i in range(j)]; x = {}; out = []
    def rec(k):
        if k == len(pairs): d = dict(e); d.update({(i, j, n): v for (i, j), v in x.items()}); out.append(d); return
        i, j = pairs[k]
        for v in (1, -1):
            x[i, j] = v
            if all((x[a,b], x[a,i], x[a,j], x[b,i], x[b,j], v) in allowed[e[a,b,i], e[a,b,j], e[a,i,j], e[b,i,j]] for a, b in C(range(i), 2)): rec(k+1)
        del x[i, j]
    rec(0); return out
def tables(n, r):
    S = list(C(range(n), r)); pr = np.array(list(itertools.permutations(range(n))), dtype=np.int8); lut = np.zeros((n,)*r, dtype=np.int16)
    for i, s in enumerate(S):
        for q in itertools.permutations(s): lut[q] = i
    P = np.zeros((len(pr), len(S)), dtype=np.int16); G = np.zeros((len(pr), len(S)), dtype=np.int8)
    for i, s in enumerate(S):
        co = [pr[:, a] for a in s]; P[:, i] = lut[tuple(co)]; inv = sum((co[a] > co[b]).astype(np.int8) for a, b in C(range(r), 2)); G[:, i] = 1 - 2*(inv % 2)
    return S, P, G
def canonical(vals, P, G, base):         # least element of the orbit under numbering and sign, exact (two machine words)
    a = np.array(vals, dtype=np.int64); sh = (base-1)//2; m = 27; best = None; keys = []
    for s in (1, -1):
        w1 = np.zeros(len(P), dtype=np.int64); w2 = w1.copy()
        for i in range(len(a)):
            d = s*a[P[:, i]]*G[:, i] + sh
            if i < m: w1 = w1*base + d
            else: w2 = w2*base + d
        keys.append((w1, w2)); k = w1 == w1.min(); c = (int(w1.min()), int(w2[k].min())); best = c if best is None or c < best else best
    w1, w2 = keys[0]; st = int(((w1 == w1[0]) & (w2 == w2[0])).sum() + ((keys[1][0] == w1[0]) & (keys[1][1] == w2[0])).sum())
    return best, 2*len(P)//st
data = load(); cur = {}; S, P, G = tables(5, 3)
for e in five: k, o = canonical([e[q] for q in S], P, G, 3); cur[k] = (o, e)
for n in (5, 6, 7):
    if n > 5:
        S, P, G = tables(n, 3); new = {}
        for o, e in cur.values():
            for d in extend(e, n-1):
                k, o2 = canonical([d[q] for q in S], P, G, 3); new[k] = (o2, d)
        cur = new
    mine = {}
    for c in data[n]:
        for b in c["orbits"]:
            e = signs(b["tangents"]); assert 0 not in e.values(); k, o = canonical([e[q] for q in S], P, G, 3); assert o == b["size"] and k not in mine; mine[k] = c["name"]
    assert set(mine) == set(cur)          # every orbit is realised by the listed tangents, none is missing
    S4, P4, G4 = tables(n, 4); cls = {}
    for c in data[n]:
        ks = set()
        for b in c["orbits"]: t = tau_table(signs(b["tangents"]), n); ks.add(canonical([t[q]//2 for q in S4], P4, G4, 5)[0])
        assert len(ks) == 1; k = ks.pop(); assert k not in cls; cls[k] = c["name"]
        t = tau_table(signs(tangents(c)), n); assert (4 in map(abs, t.values())) == (not c["half_space"])
        v = tangents(c); h = False           # half-space test from the vectors themselves
        for a, b in C(v, 2):
            m = (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]); s = [sum(x*y for x, y in zip(m, u)) for u in v if u not in (a, b)]
            h |= min(s) > 0 or max(s) < 0
        assert h == c["half_space"]
    st = {}
    for c in data[n]: st[c["status"]] = st.get(c["status"], 0) + 1
    print(f"{n} edges: sign vectors {sum(o for o, _ in cur.values())}, orbits {len(cur)}, classes of tau {len(cls)}, status {st}, outside a half-space {sum(not c['half_space'] for c in data[n])}, {time.time()-t0:.0f} s", flush=True)
    assert (sum(o for o, _ in cur.values()), len(cur), len(cls)) == {5: (384, 4, 4), 6: (23808, 32, 31), 7: (3486720, 381, 365)}[n]
    assert all(c["status"] == "no gap" for c in data[n] if not c["half_space"])
print("ALL CHECKS PASSED")
