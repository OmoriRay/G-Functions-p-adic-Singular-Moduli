"""Exact certificates for the discriminant -8 family. Run with assertions enabled."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt, lcm

from verify_averages_and_thresholds import H
from verify_v4_eisenstein_and_symmetric import (
    P, log_bounds, monomials, multiply, pivots, quadratic, v,
)


def q(x):
    return x*x+4*x+2


def j(x):
    return 32*(q(x)+8)**3/q(x)**2


def geometry():
    # After clearing denominators the polynomial degrees are <= 8 in each variable.
    assert H(-8) == (-8000, 1) and j(F(0)) == 8000
    for u in map(F, range(10)):
        b2, b4, b6 = 4*(4-u), 2*(2-4*u), -8*u
        b8 = (b2*b6-b4*b4)/4
        disc = -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
        assert disc == 128*q(u)**2 and (b2*b2-24*b4)**3 == j(u)*disc
        assert j(u) == 256*(1+q(u)/8)**3/(q(u)/8)**2
        for x in map(F, range(11, 21)):
            r = x-u
            # d(y/r)/Omega, then both rows including the exact terms.
            dy = (q(x)+r*(2*x+4))/r-2*q(x)/r
            assert dy == r-q(u)/r
            assert q(u)/r == -u-1+(x+1)-dy
            assert (x+1)*q(u)/r == 2*u+1+(u+1)*(x+1-dy)
    assert F(32*100*(2-16)*4, 8) == -22400
    for x in map(F, range(1, 11)):
        X = -q(x)/(2*x)
        dy = q(x)+x*(2*x+4)
        correction = dy/x-2*q(x)/x
        assert X*q(X) == x*q(x)*(1-2/x**2)**2/(-2)**3
        assert -2*(X+1) == 2*(x+1)-correction
        assert X == -q(2/x)/(2*(2/x))  # translation by (0,0)
        assert -q(X)/(2*X) == (x*x-2)**2/(4*x*q(x))  # x([-2]P)
    print("A  c4, discriminant, transport, quotient, doubling and exact correction")


def reductions():
    for p in (13, 23, 29, 31, 37, 61):
        E = quadratic(p, -2)
        tau = E(0, 1)
        assert (tau**p+tau).zero() and (-22400) % p and (8000*6272) % p
        points = [(x, y) for x, y in product(range(p), repeat=2) if (y*y-x*q(x)) % p == 0]
        assert len(points) == p
        torsion = [E(x, y) for x, y in product(range(p), repeat=2) if q(E(x, y)).zero()]
        assert len(torsion) == 2 and all((x+4+2*x.inv()).zero() for x in torsion)
        for x, y in points:
            if x:
                X = -q(E(x))*(2*E(x)).inv()
                Y = y*(1-2*E(x*x).inv())*(tau**3).inv()
                assert (Y*Y-X*q(X)).zero() and (Y**p+Y).zero()
    print("A  six inert reductions, trace, Frobenius and nonkernel two-torsion")


def principal_parts():
    # z=v^2, g=sqrt(1+4z+2z^2). Compare v H(phi(v))/tau and
    # L(phi(v))/(tau*v) with integrated pullbacks, including the poles.
    n = 32

    def mul(a, b):
        return [sum(a[k]*b[i-k] for k in range(i+1)) for i in range(n)]

    g, h = [F(1)], [F(1)]
    for i in range(1, n):
        g.append(({1: 4, 2: 2}.get(i, 0)-sum(g[k]*g[i-k] for k in range(1, i)))/F(2))
        h.append(-sum(g[k]*h[i-k] for k in range(1, i+1)))
    L = [a/(2*i+1) for i, a in enumerate(h)]
    R = [(h[i]+(h[i-1] if i else 0))/(2*i-1) for i in range(n)]
    assert R[0] == -1 and -R[0]-g[0]/2 == F(1, 2)
    # phi(v)=tau*v/g. Separate the -1/phi(v) contribution.
    left, right = [F(0)]*n, [a/2 for a in g]
    power, step = h, [-2*x for x in mul(h, h)]
    for i in range(n):
        for k in range(n-i):
            left[i+k] += L[i]*power[k]
            if k+i+1 < n:
                right[i+k+1] += R[i+1]*power[k]
        power = mul(power, step)
    assert left == L and right == [-r-a/2 for r, a in zip(R, g)]
    # Omitting the pole before substitution changes even the first regular term.
    assert right[1]-g[1]/2 != -R[1]-g[1]/2
    assert all(a.denominator & (a.denominator-1) == 0 for a in g+h)

    # Integrate the moving forms independently at v=0. At each v^(2i-1)
    # compare polynomials in u after multiplying the transport equation by 2q.
    for i in range(n):
        L, R, exact = [], [], []
        for m in range(i+1):
            c = F(comb(2*m, m), 4**m)
            L.append(c*h[i-m-1]/(2*i-1) if i > m else F(0))
            R.append(L[m]+c*h[i-m]/(2*i-1))
            exact.append(-c*g[i-m])  # y/(x-u)
        def at(f, k):
            return f[k] if 0 <= k <= i else 0

        def derivative(f, m):
            return sum(b*(m+1-k)*at(f, m+1-k) for k, b in enumerate((4, 8, 2)))

        for m in range(i+2):
            assert derivative(L, m) == -at(L, m)-at(L, m-1)+at(R, m)-at(exact, m)
            assert derivative(R, m) == (at(L, m)+2*at(L, m-1)+at(R, m)+at(R, m-1)
                                        -at(exact, m)-at(exact, m-1))
    print("A  base and moving Laurent primitive identities through 32 terms including pole")


def periods():
    # Solve 2q Y'=MY over Q in u. Compare with the scaled scalar equation in X.
    rows = []
    for col in range(2):
        a, c = [F(1-col)], [F(col)]
        for n in range(96):
            b, d = (a[n-1], c[n-1]) if n else (0, 0)
            a.append((c[n]-(8*n+1)*a[n]-(2*n-1)*b)/(4*(n+1)))
            c.append((a[n]+2*b+(1-8*n)*c[n]+(3-2*n)*d)/(4*(n+1)))
        rows.extend((a, c))
    A, C, B, D = rows
    common = 1
    for n in range(len(A)):
        assert sum(A[k]*D[n-k]-B[k]*C[n-k] for k in range(n+1)) == (n == 0)
        common = lcm(common, n or 1)
        for f in rows:
            scaled = f[n]*(-2)**(n//2)
            assert (scaled*4**n*common).denominator == 1
            assert v(scaled.denominator, 2) <= 2*n
        if not n % 2:
            assert v((A[n]*(-2)**(n//2)).denominator, 2) == n+v(factorial(n), 2)
        if n >= 2:
            for f in (A, B):
                # Divide the claimed C_n recurrence by tau^n.
                assert 4*n*(n-1)*f[n] == -8*(n-1)**2*f[n-1]-F((2*n-3)**2, 2)*f[n-2]
    assert A[1] == -F(1, 4) and B[1] == F(1, 4)
    print("A  matrix/scalar jets 0..96, determinant and even 2-adic losses")
    return rows


def variable(rows):
    # W_n=(2q)^n Y^(n)/n! relative to Y at indeterminate u.
    # W_{n+1}=(2q W_n' - 2n q' W_n + W_n M)/(n+1).
    M = [[[-1, -1], [1, 0]], [[1, 2], [1, 1]]]
    for row in range(2):
        W = [[F(row == col)] for col in range(2)]
        common = 1
        for n in range(1, 65):
            common = lcm(common, n)
            out = [[F(0)]*(n+1) for _ in range(2)]
            for k, poly in enumerate(W):
                for i, a in enumerate(poly):
                    for l, b in enumerate((2, 4, 1)):
                        if i+l:
                            out[k][i+l-1] += 2*(i-(n-1)*l)*a*b/n
                    for col in range(2):
                        for l, b in enumerate(M[k][col]):
                            out[col][i+l] += a*b/n
            W = out
            # Q^n times the operator on the ray equals (tau/4)^n W_n(tau X).
            for col, poly in enumerate(W):
                assert poly[0] == 4**n*rows[2*col+row][n]
                for i, a in enumerate(poly):
                    z = a*(-2)**((n+i)//2)/4**n
                    assert (z*4**n*common).denominator == 1
                    assert v(z.denominator, 2) <= 2*n
    print("B  variable divided derivatives, both rows through order 64")


def ranks(rows):
    tau = next(t for t in range(P) if (t*t+2) % P == 0)
    roots = [{x for x in range(P) if q(t*x) % P == 0} for t in (tau, -tau)]
    assert list(map(len, roots)) == [2, 2] and not roots[0] & roots[1]
    assert multiply([1, 2*tau, -1], [1, -2*tau, -1]) == [1, 0, 6, 0, 1]
    for r in (1, 2):
        basis = monomials(r)
        for sign in (-1, 1):
            cols = [[a.numerator*pow(a.denominator, -1, P)*pow(t, i, P) % P
                     for i, a in enumerate(f)] for t in (tau, sign*tau) for f in rows]
            jets = []
            for m in basis:
                z = [1]
                for f, e in zip(cols, m):
                    for _ in range(e):
                        z = multiply(z, f, len(f))
                jets.append(z)
            rank = len(pivots(jets)[0])
            if sign == -1:
                assert rank == len(basis) == (8 if r == 1 else 34)
                for m, z in zip(basis, jets):
                    assert jets[basis.index(m[4:]+m[:4])] == [x*(-1)**i % P for i, x in enumerate(z)]
            else:
                assert rank == (4 if r == 1 else 9)
            print(f"B  r={r}, right sign {sign}, rank {rank} mod {P}")

def local(rows):
    p, digits = 13, 14
    m = p**digits
    E = quadratic(m, -2)
    a, b, c = H(-20)
    assert c == 1 and (16000+b) % p == (8000**2+8000*b+a) % p**2 == 0
    # z=8000+13w. Newton lift the two simple roots of the rescaled polynomial.
    d, e = (16000+b)//p, (8000**2+8000*b+a)//p**2
    roots = [E(i, k) for i, k in product(range(p), repeat=2)
             if (E(i, k)**2+d*E(i, k)+e).zero(p)]
    assert len(roots) == 2
    A, _, B, _ = rows

    def evaluate(f, t):
        z = E(0)
        for i in reversed(range(2*digits)):
            h = f[i]*p**i
            z = z*t+h.numerator*pow(h.denominator, -1, m)
        return z

    for w in roots:
        for _ in range(4):
            w -= (w**2+d*w+e)*(2*w+d).inv()
        z = 8000+p*w
        assert (z*z+b*z+a).zero()
        u = E(0)
        for _ in range(4):
            Q = q(u)
            u -= (32*(Q+8)**3-z*Q**2)*((96*(Q+8)**2-2*z*Q)*(2*u+4)).inv()
        assert (32*(q(u)+8)**3-z*q(u)**2).zero()
        assert u.zero(p) and not u.zero(p*p)
        t = E(u.x//p, u.y//p)
        U = evaluate(B, t)*evaluate(A, t).bar()
        assert U.zero(p) and not U.zero(p*p)
        # (i,j,k)=(4a,4b_0,4b_1). Keep the trace and norm tests independent.
        shell = [(i, j, k) for i, j, k in product(range(13), range(-4, 5), range(-3, 4))
                 if 2*i*i+p*(j*j+2*k*k) == 16*20 and j % 2 == 0]
        matches = []
        for i, j, k in shell:
            y = E(j, -k)*U
            if (y+y.bar()).zero():
                assert not (y-y.bar()).zero() and not (E(j, k)*U+E(j, -k)*U.bar()).zero()
                matches.append((i, abs(j), abs(k)))
        assert matches == [(2, 4, 2)]*2+[(11, 2, 1)]*2
    print("A  two D=-20 lifts mod 13^14, mixed norm shell and sign controls")


def cutoffs():
    # Bound log(1+sqrt(2)) by monotonicity and the atanh series.
    d = 10**24
    root = isqrt(2*d*d)
    intervals = []
    for i, t in enumerate(log_bounds(2)):
        x = F(d+root+i, 2*d)
        y = (x-1)/(x+1)
        L = t+2*sum(y**(2*k+1)/(2*k+1) for k in range(20))+i*2*y**41/(41*(1-y*y))
        intervals.append((t, L))
    for delta, kappa, low in ((F(1, 6), 4, 933378928), (F(17, 100), 2, 932969554)):
        bounds = []
        for t, L in intervals:
            # Positive costs obtained by integrating the box separately.
            h = F(3, 2)
            box = ((h+L)*(8-delta)**2+2*t*((7-delta)**2+8))/(2*delta)
            cost = 7*(box+t)+delta*((kappa+9)*t+h+4*L)/2
            assert (8-3*delta/2)-(7+3*delta/2) == 1-3*delta
            bounds.append(cost/(1-3*delta))
        assert F(low, 100000) < bounds[0] < bounds[1] < F(low+1, 100000)
        print(f"A  kappa={kappa} delta={delta} ceiling {low//100000+1}")
    t, L = intervals[0]
    a, b = 2*t+F(3, 2)+L, 11*t+F(3, 2)+4*L
    # 2 delta (C-9329(1-3 delta)), with both logs rounded down.
    A, B, C = 7*a+b+6*9329, 7*(-16*a+6*t)-2*9329, 7*(64*a-14*t)
    assert A > 56013 and -25922 < B*B-4*A*C < -25921
    assert 3637*log_bounds(13)[1] < 9330 < 3638*log_bounds(13)[0]
    classes = {i for i in range(24) if i % 2 and i % 3}
    old = {i for i in classes if i % 4 == 3 or i % 3 == 2}
    new = {i for i in classes if i % 8 in (5, 7)}
    assert new-old == {13} and classes-old-new == {1}
    print("A  lower barrier 9329 for fixed costs, exponent at 13, classes mod 24")


if __name__ == "__main__":
    geometry()
    reductions()
    principal_parts()
    data = periods()
    variable(data)
    ranks(data)
    local(data)
    cutoffs()
