"""Checks of the proofs done by hand. Exact where fractions are used, otherwise double precision."""
import random, sys
import numpy as np
from volume_tools import *
random.seed(5); data = load(); T = lambda n, i: tau_table(signs(tangents(data[n][i])), n)
def elem(l, p, q, u, r):                      # matrix element (4) of the paper
    f = ((p+q+1)**2-l*l)*(l*l-(p-q)**2)*((u+r+1)**2-l*l)*(l*l-(u-r)**2); return 0.0 if f <= 1e-12 else math.sqrt(f/(4*l*l-1))/4
def path(b): return np.sort(np.abs(np.linalg.eigvalsh(np.diag(b, 1)+np.diag(b, -1)))) if len(b) else np.zeros(1)
def least(w): w = w[w > 1e-7*max(1, w[-1])] if len(w) else w; return float(w[0]) if len(w) else math.inf
# 1. four edges
def four(tw):
    a, b, c, d = [x/2 for x in tw]; l0 = max(abs(a-b), abs(c-d)); L = min(a+b, c+d)+1; n = round(L-l0)
    return n, L, [elem(l0+k, a, b, c, d) for k in range(1, n)]
err = 0; t4 = {(0, 1, 2, 3): 1}
for _ in range(60):
    tw = tuple(random.randint(1, 7) for _ in range(4)); w = spectrum(t4, tw); n, L, b = four(tw)
    if w is not None and n > 0: assert len(w) == n; err = max(err, abs(w-path(b)).max())
r1 = r2 = math.inf
for tw in itertools.product(range(1, 15), repeat=4):
    n, L, b = four(tw)
    if sum(tw) % 2 or n < 2: continue
    m = path(b)[n % 2]; H = sum(1/k for k in range(1, n)); r1 = min(r1, m/(L*n/(32*2**.5*H))); r2 = min(r2, m/((max(tw)+3)/(48*2**.5)))
print("four edges: path matrix against the operator %.0e; all 2j <= 14: value/bound >= %.3f (first bound), %.3f (second)" % (err, r1, r2)); assert err < 1e-11 and min(r1, r2) > 1
# 2. exponential decay, class 6.26
for n in range(4, 61):
    p = F(1)
    for M in range(1, n-2): p *= F(3*(n+1-M)*(n+1+M)*M*M*(2*M+3), 4*(2*M+1))/F(3*M*(M+2)*(n-M-2)*(n+M+1))
    assert p*F(9*(2*n-1)**2*(n-2)**2, 4*(2*n-3)) == F(4)**(2-n)*(n-2)**2*(2*n-1)**2*n
def klm(j, a, b, c):                           # a X + b Y + c Z in the basis |K,l,M>, moduli only (see the paper)
    j1, j2, j3, j4, j5, j6 = j; R = lambda p, q: np.arange(abs(p-q), p+q+.1); st = [(K, l, M) for l in R(j2, j4) for K in R(j1, j3) for M in R(j5, j6) if abs(K-l)-.1 <= M <= K+l+.1]
    ix = {s: i for i, s in enumerate(st)}; H = np.zeros((len(st),)*2)
    for (K, l, M), i in ix.items():
        for s, w in (((K, l-1, M), a*elem(l, j2, j4, K, M)), ((K, l, M-1), b*elem(M, j5, j6, K, l)), ((K-1, l, M), c*elem(K, j1, j3, l, M))):
            if s in ix: H[i, ix[s]] += w; H[ix[s], i] += w
    return np.sort(np.abs(np.linalg.eigvalsh(H)))
for n in (4, 5, 6, 8, 12, 16, 20):
    w = klm((.5, (n-2)/2, 1, (n-1)/2, n/2, n/2), 4, 2, 2); b = 2.**(2-n)*(n-2)*(2*n-1)*n**.5; assert len(w) == 6*n-8 and 1e-9 < w[0] <= b
    if n <= 6: assert abs(w-spectrum(T(6, 26), (1, n-2, 2, n-1, n, n))).max() < 1e-10
    print(f"6.26, n = {n}: dimension {len(w)}, smallest eigenvalue {w[0]:.5g}, bound {b:.5g}")
# 3. Pell equations
X, Y = 2, 1
for _ in range(12):
    X, Y = 7*X+12*Y, 4*X+7*Y; assert X*X-3*Y*Y == 1 and X % 2 == 0 and Y % 2
    h = lambda a, b, c: ((a+b)**2-c*c)*(c*c-(a-b)**2); assert h(F(X, 4), F(X, 4), 2) == X*X-16 and h(F(Y+1, 2), F(Y-1, 2), 2) == X*X-13
x, y = 1, 1
for _ in range(12):
    x, y = 3*x+4*y, 2*x+3*y; p = F(x-1, 4); assert x*x-2*y*y == -1 and (2*p).denominator == 1 and h(F(1), F(y, 2), F(y, 2)) == y*y-1 and 4*p*p-1+4*(p+F(1, 2))**2-1 == y*y-2
for n, i, tw, v in ((6, 4, (1, 12, 1, 12, 15, 13), (663**.5-660**.5)/2), (7, 4, (1, 1, 12, 15, 12, 2, 13), (663**.5-660**.5)/2), (7, 38, (1, 4, 1, 2, 3, 4, 1), (24**.5-23**.5)/2)):
    w = spectrum(T(n, i), tw); d = abs(w-v).min(); print(f"{n}.{i}: dimension {len(w)}, predicted eigenvalue {v:.8f}, distance to the spectrum {d:.0e}"); assert d < 1e-10
# 4. class 5.2 with common spin 1/2 and 1
t = T(5, 2); com = next(i for i in range(5) if all(i in q for q, v in t.items() if v)); oth = [i for i in range(5) if i != com]
order = next(p for p in itertools.permutations(oth) if len({tau(t, *[p[i] for i in q], com) for q in C(range(4), 3)}) == 1)
def ends(x): a, b, c, d = [y/2 for y in x]; return a+b+1, abs(a-b), c+d+1, abs(c-d)
def half_path(x):
    a, a1, b, b1 = ends(x); lo, hi = max(a1, b1), min(a, b); out = []; s = lo+.5
    while s < hi-1e-9: f, g = (a, a1) if abs((s-a)-round(s-a)) < 1e-9 else (b, b1); out.append(math.sqrt((f*f-s*s)*(s*s-g*g))/4); s += .5
    return path(out) if hi > lo else np.zeros(0)
def one_form(x):
    a, a1, b, b1 = ends(x); g = lambda s, f, f1: max(0., (f*f-s*s)*(s*s-f1*f1)); I = [m for m in np.arange(max(a1, b1), min(a, b)-.5) if m > .25]; rows = []
    for s in np.arange(I[0], I[-1]+1.5) if I else []:
        for g1, g2 in ((g(s, a, a1), g(s, b, b1)), (g(s, b, b1), g(s, a, a1))):
            r = np.zeros(len(I)); i = round(s-I[0])
            if i >= 1: r[i-1] = math.sqrt(g1*(s-1)/(4*(2*s-1)))
            if i < len(I): r[i] = math.sqrt(g2*(s+1)/(4*(2*s+1)))
            rows.append(r)
    return np.sort(np.linalg.svd(np.array(rows), compute_uv=False)) if rows else np.zeros(0)
for spin2, fun, proved in ((1, half_path, .18), (2, one_form, .125)):
    err = 0; cnt = 0; mn = math.inf
    while cnt < 25:
        x = [random.randint(1, 6) for _ in range(4)]; tw = [0]*5; tw[com] = spin2
        for i, q in enumerate(order): tw[q] = x[i]
        w = spectrum(t, tw)
        if w is None or not len(w): continue
        s = 2*fun(x); s = s[s > 1e-9]; w = w[w > 1e-9]; s = np.sort(np.r_[s, s]) if spin2 == 2 else s
        assert len(s) == len(w), (x, len(s), len(w)); err = max(err, abs(s-w).max() if len(s) else 0); cnt += 1
    for x in itertools.chain(itertools.product(range(1, 15), repeat=4), ([random.choice((random.randint(1, 8), random.randint(1, 90))) for _ in range(4)] for _ in range(8000))):
        if (sum(x)+spin2) % 2 == 0 and x[0] >= x[1] and x[2] >= x[3]: mn = min(mn, least(fun(x)))
    print(f"5.2, common spin {spin2}/2: formula against the operator {err:.0e}; smallest |lambda(C)| found {mn:.4f}, proved {proved}"); assert err < 1e-10 and mn > proved
# 5. cubic vertex, spins (1/2,1/2), (j,j), (k,k); class 6.14 has the same spectrum
cub = tau_table(signs(CUBIC), 6); mn = math.inf; q = lambda l, n1, n2: l*math.sqrt((n1*n1-l*l)*(n2*n2-l*l)/(4*l*l-1))
for n1 in range(2, 30):
    for n2 in range(n1, 40):
        w = []
        for s in (0, 1):
            b = []; l = s+1
            while l < n1:
                b.append(math.sqrt((l+1)/l)*q(l, n1, n2)); l += 1
                if l < n1: b.append(math.sqrt((l-1)/l)*q(l, n1, n2)); l += 1
            w += [z for z in path(b) if z > 1e-9]
        w = np.sort(w); mn = min(mn, w[0]/math.sqrt(1.5*n1/math.pi**2))
        if n2 <= 4: v = spectrum(cub, (n1-1, n2-1, 1, n1-1, n2-1, 1)); v = v[v > 1e-9]; assert len(v) == len(w) and abs(v-w).max() < 1e-10
print("cubic vertex: paths agree with the operator; smallest value/bound %.3f" % mn); assert mn > 1
u = T(6, 14); p, s = same_class(u, {k: (-v if len(set(k) & {0, 1, 2}) == 2 else v) for k, v in cub.items()}, 6); err = 0; cnt = 0
while cnt < 25:
    tw = [random.randint(1, 4) for _ in range(6)]; w = spectrum(cub, tw)
    if w is None or not 0 < len(w) < 45: continue
    tv = [0]*6
    for i in range(6): tv[p[i]] = tw[i]
    err = max(err, abs(w-spectrum(u, tv)).max()); cnt += 1
print("cubic vertex against class 6.14, 25 random spin sets: %.0e" % err); assert err < 1e-10
print("ALL CHECKS PASSED")
