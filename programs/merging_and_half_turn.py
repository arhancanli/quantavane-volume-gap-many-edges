"""Merging of edges (which classes reduce to fewer edges) and the half-turn that joins class 6.14 to the cubic vertex. Integers; the
last test, the half-turn on the operator itself, is numerical."""
import numpy as np
from volume_tools import *
data = load(); tab = {n: [(c, tau_table(signs(tangents(c)), n)) for c in data[n]] for n in (5, 6, 7)}; found = {}
def identify(u, n):
    if not any(u.values()): return "zero"
    if n == 4: return "four edges"
    return next(c["name"] for c, t in tab[n] if same_class(t, u, n))
for n in (5, 6, 7):
    for c, t in tab[n]:
        ed, g = merge(t, n)
        if len(ed) < n and any(t.values()):
            m = identify(restrict(t, ed), len(ed)); part = [identify(restrict(t, [x for x in ed if x != y]), len(ed)-1) for y, h in zip(ed, g) if len(h) > 1 and len(ed) > 4]
            r = "merges to four edges" if m == "four edges" else "merges to " + m; found[c["name"]] = (r, part); print(c["name"], "groups", [h for h in g if len(h) > 1], r, "; with a merged spin 0:", part or "zero")
special = {c["name"] for n in (6, 7) for c in data[n] if c["reason"].startswith("merges")}
assert special <= set(found) and all(found[c["name"]][0] == c["reason"] for n in (6, 7) for c in data[n] if c["name"] in special)
assert all(c["half_space"] for n in (5, 6, 7) for c in data[n] if c["name"] in found)
# half-turn: S = {0,1,2} = +x,+y,+z, S' = -x,-y,-z
t = tau_table(signs(CUBIC), 6); assert len({tau(t, 0, 1, 2, w) for w in (3, 4, 5)}) == 1 and len({tau(t, w, 3, 4, 5) for w in (0, 1, 2)}) == 1
u = {q: (-v if len(set(q) & {0, 1, 2}) == 2 else v) for q, v in t.items()}
print("cubic vertex turned:", identify(u, 6), "; cubic vertex itself in the list:", any(same_class(s, t, 6) for _, s in tab[6])); assert identify(u, 6) == "6.14"
def spin(tj):
    d = tj+1; p = np.zeros((d, d), complex)
    for i in range(1, d): p[i-1, i] = np.sqrt(i*(tj+1-i))
    return [(p+p.conj().T)/2, (p-p.conj().T)/2j, np.diag([tj/2-i for i in range(d)]).astype(complex)]
for tw in ((1,1,1,1,1,1), (2,1,1,1,1,2), (1,2,1,2,1,1), (1,2,3,1,1,2), (2,2,1,1,2,2)):
    ds = [x+1 for x in tw]; J = [[np.kron(np.kron(np.eye(int(np.prod(ds[:i]))), s), np.eye(int(np.prod(ds[i+1:])))) for s in spin(x)] for i, x in enumerate(tw)]
    sq = lambda idx: sum(sum(J[i][a] for i in idx) @ sum(J[i][a] for i in idx) for a in range(3)); w, V = np.linalg.eigh(sq(range(6))); Z = V[:, w < 1e-8]
    def op(t): return Z.conj().T @ sum(t[q+(5,)]*s*J[q[0]][a] @ J[q[1]][b] @ J[q[2]][c] for q in C(range(5), 3) if t[q+(5,)] for (a, b, c), s in (((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1))) @ Z
    w, V = np.linalg.eigh(Z.conj().T @ sq((0, 1, 2)) @ Z); k = np.rint(np.sqrt(1+4*w)-1).astype(int); U = (V*(-1.0)**((k-k.min())//2)) @ V.conj().T
    d = abs(U @ op(t) @ U.conj().T - op(u)).max(); print("spins", [f"{x}/2" for x in tw], "dimension", Z.shape[1], "|U Q_cubic U^-1 - Q_6.14| = %.0e" % d); assert d < 1e-12
print("ALL CHECKS PASSED")
