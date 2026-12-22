"""Exact tools for the operator Q = sum eps(IJK) J_I.(J_J x J_K) on invariants of N spins.
Q depends on the signs only through tau(IJKL) = eps(IJK) - eps(IJL) + eps(IKL) - eps(JKL).
Spins are passed doubled (integers). Q = i R with R rational in the bases used here."""
import itertools, json, math, os
from fractions import Fraction as F
C = itertools.combinations
HERE = os.path.dirname(os.path.abspath(__file__))
CUBIC = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0), (0, -1, 0), (0, 0, -1)]

def load():
    return {int(k): v for k, v in json.load(open(os.path.join(HERE, "data", "classes.json"))).items()}
def tangents(c): return [tuple(v) for v in c["orbits"][0]["tangents"]]

def psgn(t):
    s = 1
    for a in range(len(t)):
        for b in range(a + 1, len(t)):
            if t[a] > t[b]: s = -s
    return s
def det3(a, b, c):
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def signs(v):
    d = {t: det3(*[v[i] for i in t]) for t in C(range(len(v)), 3)}
    return {t: (x > 0) - (x < 0) for t, x in d.items()}
def tau_table(e, n):
    return {q: e[q[0], q[1], q[2]] - e[q[0], q[1], q[3]] + e[q[0], q[2], q[3]] - e[q[1], q[2], q[3]] for q in C(range(n), 4)}
def tau(t, *q): return 0 if len(set(q)) < 4 else psgn(q) * t[tuple(sorted(q))]

# ---------- reduction to the weight space of the small spins (Lemma "large spins" of the paper)
def weight_basis(tw, dd, big=None):
    """states given by the numbers of lowerings k_I; 'big' marks one spin too large to enumerate"""
    tot = (sum(tw) - dd) // 2; out = []
    if big is None: return [k for k in itertools.product(*[range(t+1) for t in tw]) if sum(k) == tot]
    for k in itertools.product(*[range(t+1) if i != big else (0,) for i, t in enumerate(tw)]):
        r = tot - sum(k)
        if 0 <= r <= tw[big]: k = list(k); k[big] = r; out.append(tuple(k))
    return out
def low(k, I): k = list(k); k[I] += 1; return tuple(k)
def up(k, I): k = list(k); k[I] -= 1; return tuple(k)
def pencil(t, small, P, L, tw, dd, big=None):
    """Rational matrices A, B with Q = i(x A + B): x W_z - W^- S^+/2 + q3 in the basis of products (J^-)^k |j,j>."""
    m = len(small); bas = weight_basis(tw, dd, big); ix = {k: a for a, k in enumerate(bas)}; n = len(bas)
    A = [[F(0)]*n for _ in range(n)]; B = [[F(0)]*n for _ in range(n)]
    z = lambda k, I: F(tw[I] - 2*k[I], 2)
    s3 = [(q, tau(t, *[small[i] for i in q], L)) for q in C(range(m), 3)]
    s2 = [(q, tau(t, *[small[i] for i in q], P, L)) for q in C(range(m), 2)]
    def addz(M, k, a, I, J, c):              # c (J_I x J_J)_z / i
        if k[I] and k[J] < tw[J]: M[ix[low(up(k, I), J)]][a] += c*F(k[I]*(tw[I]+1-k[I]), 2)
        if k[J] and k[I] < tw[I]: M[ix[low(up(k, J), I)]][a] -= c*F(k[J]*(tw[J]+1-k[J]), 2)
    for a, k in enumerate(bas):
        for (I, J), c in s2:
            if not c: continue
            addz(A, k, a, I, J, c)
            for M in range(m):               # -(1/2) W^- S^+
                if k[M]:
                    k1 = up(k, M); f = k[M]*(tw[M]+1-k[M])
                    if k1[I] < tw[I]: B[ix[low(k1, I)]][a] -= F(c, 2)*f*z(k1, J)
                    if k1[J] < tw[J]: B[ix[low(k1, J)]][a] += F(c, 2)*f*z(k1, I)
        for (I, J, K), c in s3:
            if c:
                for p, q, r in ((I, J, K), (J, K, I), (K, I, J)): addz(B, k, a, q, r, c*z(k, p))
    return A, B

# ---------- numerical spectrum for any spins (the same reduction, restricted by (S^+)^(2x+1) v = 0)
def spectrum(t, tw):
    import numpy as np
    N = len(tw); o = sorted(range(N), key=lambda i: tw[i]); L, P = o[-1], o[-2]; small = sorted(o[:-2]); ts = [tw[i] for i in small]
    if sum(tw) % 2 or 2*tw[L] > sum(tw): return None
    dd = tw[L] - tw[P]; bas = weight_basis(ts, dd); A, B = pencil(t, small, P, L, ts, dd); f = math.factorial
    M = np.array([[float(a)*tw[P]/2 + float(b) for a, b in zip(r, q)] for r, q in zip(A, B)])
    nr = np.sqrt(np.array([float(math.prod(f(k)*f(j)//f(j-k) for k, j in zip(b, ts))) for b in bas])); M = nr[:, None]*M/nr[None, :]
    if sum(ts) - dd > 2*tw[P]:
        X = np.eye(len(bas)); b = bas
        for step in range(tw[P] + 1):
            nb = weight_basis(ts, dd + 2*(step+1)); ix = {k: i for i, k in enumerate(nb)}; S = np.zeros((len(nb), len(b)))
            for a, k in enumerate(b):
                for I in range(len(ts)):
                    if k[I]: S[ix[up(k, I)], a] += k[I]*(ts[I]+1-k[I])
            X = S @ X; b = nb
        if len(X):
            X = X/nr[None, :]; U, s, Vt = np.linalg.svd(X/(abs(X).max() or 1)); Z = Vt[int((s > 1e-9*max(1, s[0])).sum()):].T
            M = Z.T @ M @ Z
    return np.sort(np.abs(np.linalg.eigvals(M).imag)) if len(M) else np.zeros(0)

# ---------- merging of edges, relabelling
def merge(t, n):
    """edges a,b with tau(ab..)=0 and tau(aijk)=tau(bijk) act through J_a+J_b only"""
    ed = list(range(n)); g = {i: [i] for i in ed}
    while True:
        for a, b in C(ed, 2):
            o = [i for i in ed if i not in (a, b)]
            if all(tau(t, a, b, i, j) == 0 for i, j in C(o, 2)) and all(tau(t, a, i, j, k) == tau(t, b, i, j, k) for i, j, k in C(o, 3)):
                g[a] += g.pop(b); ed.remove(b); break
        else: return ed, list(g.values())
def restrict(t, ed): return {q: t[tuple(ed[i] for i in q)] for q in C(range(len(ed)), 4)}
def same_class(t, u, n):
    """a numbering p and a sign s with u(q) = s t(p(q)), or None"""
    if sorted(map(abs, t.values())) != sorted(map(abs, u.values())): return None
    for s in (1, -1):
        def rec(p):
            k = len(p)
            if k == n: return p
            for x in range(n):
                if x not in p and all(u[a + (k,)] == s*tau(t, *[(p+[x])[i] for i in a + (k,)]) for a in C(range(k), 3)):
                    r = rec(p + [x])
                    if r: return r
        r = rec([])
        if r: return r, s
    return None
