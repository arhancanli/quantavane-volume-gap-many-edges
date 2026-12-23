"""Checks of Section 8.9 of the paper: large spins of a fixed shape.  Self-contained, standard library and numpy.
1 the two examples for n = 1, exact: rank and inertia of Q^2 on a closed half, with a control that must fail      2 the examples for n = 1, 2, 3 in floating point
3 one face with real differences d: zero modes, no singular value below 1, the path of the proof; the weights 1,2,1 as a control
4 the motion and its contacts for the three kinds of limit shapes, with a control      5 the bound for D^2, the conditions of the examples, and the closed spins with some d = 0
The number n_0 of Theorem 43 and the constant of Theorem 45 are not computed, so no program can test these two theorems as a whole."""
import itertools, math
import numpy as np
from fractions import Fraction as F
rng = np.random.default_rng(5)
A3 = lambda n: [(3*n, 2*n)]*3                          # the spins 3n, 2n on every axis
B3 = lambda n: [(3*n, 2*n), (3*n, 2*n), (n+1, 1)]      # only the smaller spin of the third axis stays bounded
def dt(spins): return [abs(a-b) for a, b in spins], [a+b for a, b in spins]
def xsq(d, t, l): return ((t+1)**2-l*l)*(l*l-d*d)/(4*l*l-1)                                            # x(l)^2, between l-1 and l
def nodes(d, t):
    ok = [l for l in itertools.product(*[range(a, b+1) for a, b in zip(d, t)]) if 2*max(l) <= sum(l)]
    return [l for l in ok if sum(l) % 2], [l for l in ok if sum(l) % 2 == 0 and sum(l)]
def steps(S, T):
    """the pairs (i, j, axis, larger l) of neighbours S[i], T[j]"""
    at = {l: j for j, l in enumerate(T)}
    for i, l in enumerate(S):
        for a in range(3):
            for e in (1, -1):
                m = l[:a]+(l[a]+e,)+l[a+1:]
                if m in at: yield i, at[m], a, (m if e == 1 else l)

# 1. exact.  gamma(x/2) for an integer x is a fraction times pi^(-1/2) (x even) or pi^(1/2) (x odd); in D_T^2 D_S^2 the powers of pi cancel.
def gam(x):
    k = (x+1)//2; f = math.factorial
    return F(4**k*f(k)**2, f(2*k)) if x % 2 == 0 else F(f(2*k), 4**k*f(k)*f(k-1))
def dsq(l):
    s = sum(l); return 4*gam(s+1)*math.prod(gam(s-2*c) for c in l)                                     # D^2 without the power of pi
def exact(spins):
    """Q^2 on the closed half S, up to a congruence: A^T (D_T^2/w_T^2) A/4 - x^2 w_S^2/D_S^2 with a rational matrix A"""
    d, t = dt(spins); S, T = nodes(d, t); w = []
    for a in range(3):                                                                                 # w(l)^2 w(l-1)^2 x(l)^2 = 1
        v = {d[a]: F(1)}
        for l in range(d[a]+1, t[a]+1): v[l] = 1/(xsq(F(d[a]), F(t[a]), F(l))*v[l-1])
        w.append(v)
    W = lambda l: math.prod(w[a][l[a]] for a in range(3))
    A = [dict() for _ in T]
    for i, j, a, up in steps(S, T): A[j][i] = math.prod(w[b][up[b]] for b in range(3) if b != a)
    G = [[F(0)]*len(S) for _ in S]
    for l, row in zip(T, A):
        c = dsq(l)/(4*W(l))
        for i, u in row.items():
            for k, v in row.items(): G[i][k] += c*u*v
    return G, [W(l)/dsq(l) for l in S]
def pivots(G, h, x2):
    """signs of the pivots of G-x2 h, (positive, zero, negative), by fraction-free elimination.  For x2 = 0 the matrix is >= 0, so a pivot 0 has a zero row"""
    n = len(G); M = np.array(G, dtype=object); M[range(n), range(n)] -= x2*np.array(h, dtype=object)
    q = math.lcm(*{x.denominator for x in M.flat}); M = np.array([[int(x*q) for x in row] for row in M], dtype=object)
    last, out = 1, [0, 0, 0]
    for i in range(n):
        p = M[i, i]
        if p == 0:
            assert x2 == 0 and not M[i, i:].any(); out[1] += 1; continue
        out[0 if (p > 0) == (last > 0) else 2] += 1
        M[i+1:, i+1:] = (M[i+1:, i+1:]*p-np.outer(M[i+1:, i], M[i, i+1:]))//last; last = p
    return tuple(out)
print('1 exact, n = 1')
for name, spins, lo, hi in (('3n,2n on every axis', A3(1), F(8559, 1000), F(85592, 10000)), ('3n,2n twice and n+1,1', B3(1), F(7373, 1000), F(7374, 1000))):
    G, h = exact(spins); zero = pivots(G, h, 0)[1]
    claim = lambda x: pivots(G, h, x*x)[2] == zero                                                     # below x there is nothing but the zero modes
    assert pivots(G, h, 0)[2] == 0 and claim(lo), name
    assert not claim(hi), name                                                                         # control: this must fail
    print(f'  {name}: {len(G)} nodes, zero modes {zero}, no other |lambda| below {float(lo)}, but one below {float(hi)}')
print('  control: with the upper number in place of the lower one the statement is false')

# 2. floating point, from the matrix elements of Q (not from D): |<l-1|Q|l>| = x(l) sqrt((sigma+1)(k_i+1) k_j k_k)/2
def block(spins, weights=(1, 1, 1)):
    d, t = dt(spins); S, T = nodes(d, t); M = np.zeros((len(T), len(S)))
    for i, j, a, up in steps(S, T):
        s = sum(up); k = [s-2*c for c in up]
        M[j, i] = weights[a]*.5*math.sqrt(xsq(d[a], t[a], up[a])*(s+1)*(k[a]+1)*k[a-1]*k[a-2])
    return M
def small(M):
    s = np.sqrt(np.maximum(np.linalg.eigvalsh(M.T@M if M.shape[1] <= M.shape[0] else M@M.T), 0)); z = s < 1e-4
    return z.sum()+max(0, M.shape[1]-M.shape[0]), s[~z].min()
print('2 smallest non-zero |lambda|, floating point')
for name, fam, want in (('3n,2n on every axis', A3, (8.559, 24.194, 46.371)), ('3n,2n twice and n+1,1', B3, (7.374, 17.861, 31.347))):
    got = [small(block(fam(n)))[1] for n in (1, 2, 3)]
    assert all(abs(g-w) < 1e-3 for g, w in zip(got, want)), got
    print(f'  {name}: '+', '.join(f'{g:.3f}' for g in got)+' for n = 1, 2, 3')

# 3. one face, real d
def face(mu2, dg, dh, Nf, weights=(1, 1, 1)):
    """Z from {k_f >= 1, odd} to {k_f >= 0, even}; f is the first axis, mu2 = twice the smaller spins; s = l-d are integers, -k_f = L = s_f-s_g-s_h+Nf+1-2mu_f"""
    d = (dg+dh+Nf+1-mu2[0], dg, dh); t = [a+m for a, m in zip(d, mu2)]
    kf = lambda s: s[1]+s[2]-s[0]-Nf-1+mu2[0]
    R = list(itertools.product(*[range(m+1) for m in mu2])); S = [s for s in R if kf(s) > 0 and kf(s) % 2]; T = [s for s in R if kf(s) >= 0 and kf(s) % 2 == 0]
    M = np.zeros((len(T), len(S)))
    for i, j, a, up in steps(S, T): M[j, i] = weights[a]*math.sqrt(xsq(d[a], t[a], d[a]+up[a]))
    return M
def jG(mu, dg, dh, Nf):
    d = (dg+dh+Nf+1-2*mu[0], dg, dh); j = [a+m for a, m in zip(d, mu)]; b = [math.sqrt(a*a-m*m) for a, m in zip(j, mu)]
    return j[1]+j[2]-j[0], b[1]+b[2]-b[0], [x/y for x, y in zip(b, j)]
print('3 one face, real d')
for name, mu2, d0, Nf in (('3n,2n on every axis, n = 1', (4, 4, 4), 1., 2), ('3n,2n twice and n+1,1, n = 2', (8, 8, 2), 2., 5)):
    out = [small(face(mu2, d0+s, d0+s, Nf)) for s in (0, .37, 3, 100)]
    assert len({z for z, _ in out}) == 1 and min(s for _, s in out) > 1, out
    print(f'  {name}: zero modes {out[0][0]} for all d, next singular values '+' '.join(f'{s:.3f}' for _, s in out))
c = small(face((8, 8, 8), 2., 2., 5, (1, 2, 1)))[1]
assert c < .9
print(f'  control, weights 1,2,1, n = 2: next singular value {c:.3f}, smaller than 1')
low = math.inf
for _ in range(80):                                                                                   # the path: the smaller h first, then both with the same h
    mu = rng.uniform(.05, 1, 3); mu /= mu.max(); dg, dh = rng.uniform(.1, 3, 2); kap = rng.uniform(.05, 1)*mu.sum(); Nf = mu.sum()-kap-1
    if dg+dh+Nf+1-2*mu[0] < .1: continue
    k0, g0, h0 = jG(mu, dg, dh, Nf)
    if g0 < .05: continue
    for _ in range(40):
        _, g, h = jG(mu, dg, dh, Nf); low = min(low, g-min(g0, min(h0[1:])*k0))
        jg, jh = dg+mu[1], dh+mu[2]; rg, rh = jg/mu[1], jh/mu[2]                                       # h increases with j/mu
        if rg < rh*(1-1e-12): dg = min(jg*1.1, rh*mu[1])-mu[1]
        elif rh < rg*(1-1e-12): dh = min(jh*1.1, rg*mu[2])-mu[2]
        else: dg, dh = jg*1.1-mu[1], jh*1.1-mu[2]
assert low > -1e-9
print('  the path: G_f stays above min(G_f, min(h_g, h_h) kappa_f) of the start')

# 4. the motion.  Lengths divided by n; f is the first axis, L = l_f-l_g-l_h
tm = np.linspace(0, 2*np.pi, 73)[1:-1]; sn, cs = np.sin(tm/2), np.cos(tm/2)
def length(l, v, eta): return np.sqrt((l*cs+2*v*sn)**2+(eta*sn)**2)
def r2(l, d, t): return (t*t-l*l)*(l*l-d*d)/(4*l*l)
good = bad = 0; err = 0.
while good < 300 or bad < 60:
    mu = rng.uniform(0, 1, 3)*(rng.random(3) < .85); d = rng.uniform(.05, 3, 3); d[0] = max(.05, d[1]+d[2]+rng.uniform(-2, 1)); t = d+2*mu
    lg, lh = d[1:]+rng.random(2)*2*mu[1:]; l = np.array([lg+lh, lg, lh])
    if not d[0] <= l[0] <= t[0]: continue
    r = np.sqrt(np.maximum(r2(l, d, t), 0)); vg, vh = rng.uniform(-1, 1, 2)*r[1:]; v = np.array([vg+vh, vg, vh])
    if abs(v[0]) > r[0]: continue
    eta = t*d/l; G = math.sqrt(t[1]*d[1])+math.sqrt(t[2]*d[2])-math.sqrt(t[0]*d[0]); kap = (d[1]+t[1]+d[2]+t[2]-d[0]-t[0])/2
    path = [length(l[i], v[i], eta[i]) for i in range(3)]; L = path[0]-path[1]-path[2]
    if G > .01 and kap > 0:
        c = .5*(eta[1]**2/l[1]+eta[2]**2/l[2]-eta[0]**2/l[0]); assert L.max() < 0 and c >= ((eta[1]+eta[2])**2-eta[0]**2)/(2*l[0])-1e-9 and eta[1]+eta[2] > eta[0]; good += 1
        for i in range(3):                                                                             # m^2 = r^2-l'^2 is constant along the motion
            q = path[i]**2; dq = -.5*l[i]**2*np.sin(tm)+2*l[i]*v[i]*np.cos(tm)+2*v[i]**2*np.sin(tm)+.5*eta[i]**2*np.sin(tm)
            err = max(err, np.ptp(r2(path[i], d[i], t[i])-dq**2/(4*q)))
    elif eta[1]+eta[2] < eta[0]-.05: assert L.max() > 0; bad += 1
assert err < 1e-9
mixed = 0
while mixed < 300:                                                                                    # d_g finite, d_h and d_f infinite: L = Z(t)+q-l_g(t), q = j_f-j_h
    mu, d = rng.uniform(0, 1), rng.uniform(.05, 3); t = d+2*mu; q = rng.uniform(-1, 4); G = math.sqrt(t*d)-q
    if G < .01: continue
    l = d+rng.random()*2*mu; Z = l-q; v = rng.uniform(-1, 1)*math.sqrt(max(r2(l, d, t), 0)); eta = t*d/l
    S = eta-l+2*Z; c = S+(eta-l)**2/(2*l); L = Z*np.cos(tm)+v*np.sin(tm)+q-length(l, v, eta)
    assert S >= 2*G-1e-9 and (L <= -S*sn**2+1e-9).all() and abs(c-2*Z-(eta*eta-l*l)/(2*l)) < 1e-9; mixed += 1
    e = 1e-4; second = (Z*(2*math.cos(e)-2)-sum(math.hypot(l*math.cos(s/2)+2*v*math.sin(s/2), eta*math.sin(s/2)) for s in (e, -e))+2*l)/e**2
    assert abs(second+c/2) < 1e-4*(1+c+v*v/l)**2
    D = 1e7; mh = 1.; sh = rng.uniform(.5, 1.5); sf = Z+sh-mh; jh = D+mh                                    # the same S from large finite d: eta_i-l_i = -2(s_i-mu_i)
    assert abs((D*(D+2*mh)/(D+sh)-(D+sh))+2*(sh-mh)) < 1e-5
full = 0
while full < 300:                                                                                     # all d infinite: at a contact L(t) = kappa_f (cos t-1), here for d = 10^6
    mu = rng.uniform(0, 1, 3); kap = rng.uniform(.05, 1)*mu.sum(); D = 1e6; d = np.array([2*D+mu[1]+mu[2]-mu[0]-kap, D, D]); t = d+2*mu
    lg, lh = d[1:]+rng.random(2)*2*mu[1:]; l = np.array([lg+lh, lg, lh])
    if not d[0] <= l[0] <= t[0]: continue
    r = np.sqrt(np.maximum(r2(l, d, t), 0)); vg, vh = rng.uniform(-1, 1, 2)*r[1:]; v = np.array([vg+vh, vg, vh])
    if abs(v[0]) > r[0]: continue
    path = [length(l[i], v[i], t[i]*d[i]/l[i]) for i in range(3)]
    assert abs(path[0]-path[1]-path[2]+2*kap*sn**2).max() < 1e-4; full += 1
print(f'4 contacts: {good} with finite d, {mixed} with one finite d, {full} with all d large, all with L < 0 at the other times; control with S < 0: {bad}, all with L > 0 at some time')

# 5. D^2, the conditions of the examples, and spins with some d = 0
def Dsq(l):
    s = sum(l); g = lambda x: math.gamma(x/2+1)/math.gamma(x/2+.5); return 4*g(s+1)*math.prod(g(s-2*c) for c in l)
for n in range(1, 5):
    m = min(Dsq(l) for half in nodes(*dt(A3(n))) for l in half); assert m >= 1.38*n**1.5                   # here delta n of the theorem is n
def protruding(d, t): return [f for f in range(3) if t[f] > sum(d)-d[f]]
for n in range(1, 60):
    for spins, m, pro in ((A3(n), 2*n, 3), (B3(n), 2*n, 3 if n == 1 else 2)):
        d, t = dt(spins); P = protruding(d, t); j = [a+b for a, b in zip(d, [min(s) for s in spins])]; assert len(P) == pro and 2*min(d) >= m
        for f in P:
            assert 2*(sum(j)-2*j[f]) >= m and 2*(sum(math.sqrt(a*b) for a, b in zip(t, d))-2*math.sqrt(t[f]*d[f])) >= m
pairs = [(a, b) for a in range(1, 7) for b in range(1, a+1)]; count = 0                                     # twice the spins
for spins in itertools.product(pairs, repeat=3):
    d, t = dt(spins)
    if 0 not in d or sum(t) % 2 or sum(b for _, b in spins) % 2: continue                                  # mu an integer, some d = 0
    whole = [i for i in range(3) if t[i] % 2 == 0]; P = protruding(d, t)
    if len(whole) == 1 and whole[0] in P and len(P) > 1: continue                                          # mixed
    a = whole[0]; assert len(whole) == 3 or (d[a] == 0 and t[a] <= sum(d)); count += 1
print(f'5 D^2 >= 1.38 (delta n)^(3/2) for n < 5; the examples satisfy the conditions with delta = 1/2 for n < 60; {count} closed choices with some d = 0, all in Theorem 6 (iv) or (v)')
print('ALL CHECKS PASSED')
