"""Families of spins along which the smallest non-zero eigenvalue tends to 0 (two or three large spins).  Exact, python-flint.
det(t-R) = t^k0 prod(t^2+lambda^2), so c_k0/c_(k0+2) = 1/sum(1/lambda^2) and lambda_min^2 <= (number of pairs) c_k0/c_(k0+2).
The coefficients are polynomials in x, interpolated from more points than their degree; the certificate is deg c_k0 < deg c_(k0+2).
Option --table rewrites data/table_seven_edges.txt."""
import sys, time
from flint import fmpq_mat, fmpq, fmpq_poly
from volume_tools import *
def coeffs(A, B, x):
    n = len(A); e = [x*A[i][j] + B[i][j] for i in range(n) for j in range(n)]
    return fmpq_mat(n, n, [fmpq(v.numerator, v.denominator) for v in e]).charpoly().coeffs()
def interpolate(xs, ys):
    a = list(ys); n = len(a)
    for j in range(1, n):
        for i in range(n-1, j-1, -1): a[i] = (a[i]-a[i-1])/(xs[i]-xs[i-j])
    p = fmpq_poly([0])
    for i in range(n-1, -1, -1): p = p*fmpq_poly([-xs[i], 1]) + fmpq_poly([a[i]])
    return p
def certify(c, n):
    f = c["family"]; t = tau_table(signs(tangents(c)), n); P, L, d = f["P"], f["L"], f["d2"]; small = [i for i in range(n) if i not in (P, L)]
    if f["kind"].startswith("two"):
        A, B = pencil(t, small, P, L, f["small"], d); mat = lambda x: (A, B, F(x)); size = len(A); per = 1
    else:                                      # spins x, 3x, 3x + d/2; entries of degree <= 3 in x
        big = small.index(f["Z"])
        def mat(x): tw = list(f["small"]); tw.insert(big, 2*x); return pencil(t, small, P, L, tw, d, big) + (F(3*x),)
        size = len(mat(50)[0]); per = 3
    xs = [fmpq(50+i) for i in range(per*size+3)]; rows = [coeffs(*mat(50+i)) for i in range(len(xs))]; assert all(len(r) == size+1 for r in rows)
    k0 = next(k for k in range(size+1) if any(r[k] != 0 for r in rows)); assert all(r[k] == 0 for r in rows for k in range(size+1) if (size-k) % 2)
    a, b = (interpolate(xs, [r[k] for r in rows]) for k in (k0, k0+2)); assert a.degree() < b.degree()
    return size, k0, a.degree(), b.degree(), (size-k0)//2*a[a.degree()]/b[b.degree()]
def spins(c, n):
    f = c["family"]; h = lambda t: str(t//2) if t % 2 == 0 else f"{t}/2"; s = [None]*n
    if "Z" in f: s[f["Z"]] = "x"; s[f["P"]] = "3x"; s[f["L"]] = "3x" + (f"+{h(f['d2'])}" if f["d2"] else "")
    else: s[f["P"]] = "x"; s[f["L"]] = "x" + (f"+{h(f['d2'])}" if f["d2"] else "")
    r = [i for i in range(n) if s[i] is None]
    for i, q in zip(r, f["small"]): s[i] = h(q)
    return "(" + ", ".join(s) + ")"
t0 = time.time(); data = load(); table = []
for n in (6, 7):
    cnt = 0
    for c in data[n]:
        if "family" not in c: txt = f"{c['name']}: {c['status']} ({c['reason']})"
        else:
            z, k0, a, b, r = certify(c, n); cnt += 1
            txt = f"{c['name']}: no gap, spins {spins(c, n)}, size {z}, kernel {k0}, degrees {a} < {b}, lambda_min^2 <= {r} x^{a-b} (1+o(1))"
        if n == 6: print(txt)
        else: table.append(f"{txt}; sign vectors {c['sign_vectors']}; tangents {' '.join('(%d,%d,%d)' % v for v in tangents(c))}")
    print(f"{n} edges: {cnt} certificates, {time.time()-t0:.0f} s", flush=True); assert cnt == {6: 23, 7: 351}[n]
path = os.path.join(HERE, "data", "table_seven_edges.txt")
if "--table" in sys.argv: open(path, "w").write("\n".join(table) + "\n")
assert open(path).read().split("\n")[:-1] == table
print("ALL CHECKS PASSED")
