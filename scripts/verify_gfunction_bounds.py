"""Exact arithmetic checks for the period and Pade estimates."""
import sys
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, gcd, isqrt, lcm, prod

sys.dont_write_bytecode = True
from verify_averages_and_thresholds import (
    H, SERIES, class_polys, convolution, echelon, poly_product, rank_mod, shifted,
    truncated_product, v, val,
)


def vp(x, p):
    return val(x.numerator, p) - val(x.denominator, p)


def periods(length):
    # Row (A,B) from the scalar equation, (C,D) from C=2*d*A'+lambda*A.
    a, b = [F(1), F(1, 4)], [F(0), F(1, 4)]
    for n in range(1, length):
        for f in (a, b):
            f.append(3*n*f[n]/(2*(n+1)) - F((2*n-1)**2, 8*n*(n+1))*f[n-1])

    def second(f):
        return [4*(n+1)*f[n+1] - (6*n+1)*f[n]
                + ((2*n-1)*f[n-1] if n else 0) for n in range(length)]

    return a[:-1], b[:-1], second(a), second(b)


def check_periods():
    size = 100
    a, b, c, d = periods(size)
    assert [x-y for x, y in zip(truncated_product(a, d), truncated_product(b, c))] == [1]+[0]*(size-1)
    denominator = 1
    for n in range(1, size):
        denominator = lcm(denominator, 2*n-1, 2*n)
        loss = 3*(n//2) + 2*(n % 2) + val(factorial(n), 2)
        assert max(-vp(a[n], 2), -vp(b[n], 2)) == loss
        for f in (a, b, c, d):
            assert (2**(5*n//2) * denominator) % f[n].denominator == 0
            assert val(f[n].denominator, 2) <= 5*n//2
        for f, g in ((a, c), (b, d)):
            assert 2*((n-1)*(g[n-1]-f[n-1])-n*(g[n]-f[n])) == g[n-1]
            assert 2*(-2*n*g[n]+(n-1)*g[n-1]) == -f[n-1]+g[n-1]
    assert a[2] == F(1, 8) and b[2] == F(3, 16)
    assert all(2*n < 3**(n-1) for n in range(3, size))
    print(f"A  {size} Picard-Fuchs terms, determinant, denominators and radii")
    return a, b, c, d


def pair_mul(z, w, m):
    a, b = z
    c, d = w
    return (a*c-b*d) % m, (a*d+b*c) % m


def pair_eval(f, z, m):
    x, y = 0, 0
    for t in reversed(f):
        x, y = pair_mul((x, y), z, m)
        x = (x+t) % m
    return x, y


def gaussian_roots(f, p, digits):
    """Simple residual roots in the unramified quadratic ring."""
    derivative = [k*c for k, c in enumerate(f)][1:]
    for z in product(range(p), repeat=2):
        if pair_eval(f, z, p) != (0, 0):
            continue
        x, y = pair_eval(derivative, z, p)
        if not (x or y):
            continue
        scale = pow(x*x+y*y, -1, p)
        m = p
        for _ in range(1, digits):
            m *= p
            u, v = pair_mul(pair_eval(f, z, m), (x*scale, -y*scale), m)
            z = (z[0]-u) % m, (z[1]-v) % m
        assert pair_eval(f, z, m) == (0, 0)
        yield z


def poly_sum(a, b):
    out = [0]*max(len(a), len(b))
    for f in (a, b):
        for j, x in enumerate(f):
            out[j] += x
    return out


def legendre_cm_equation(n, p):
    # Clear the denominator in H_{-n}(J(-1+pX)).
    a = [3, -3*p, p*p]
    num = [256*x for x in poly_product(poly_product(a, a), a)]
    den = poly_product([1, -2*p, p*p], [4, -4*p, p*p])
    f, power = [1], [1]
    for coeff in H(-n)[-2::-1]:
        power = poly_product(power, den)
        f = poly_sum(poly_product(f, num), [coeff*d for d in power])
    return [u//gcd(*f) for u in f]


def norm_candidates(n, p):
    """Twice the coefficients in phi = a*i+b*pi+c*i*pi."""
    for a in range(isqrt(4*n)+1):
        r, rem = divmod(4*n-a*a, p)
        if rem:
            continue
        for b in range(isqrt(r)+1):
            c = isqrt(r-b*b)
            if b*b+c*c == r and (b or c):
                for sign in (1, -1):
                    yield b, sign*c


def check_cm_elimination():
    digits = 11
    a, b, _, _ = periods(2*digits+3)
    total = mixed = wild = 0
    for p in (3, 7, 11, 19):
        mod = p**digits
        # Evaluate at pX, including rational Taylor denominators.
        af, bf = (scaled_period(row, p, digits) for row in (a, b))
        for n in range(3, 121):
            if n % 4 not in (0, 3):
                continue
            if pow(-n, (p-1)//2, p) != p-1:
                continue
            for t in gaussian_roots(legendre_cm_equation(n, p), p, digits):
                if t[0] % p == t[1] % p == 0:
                    continue
                x, y = pair_eval(af, t, mod)
                u, v = pair_mul(pair_eval(bf, t, mod), (x, -y), mod)
                # (b-ic)B(t)A(t^sigma) + conjugate = 2(b*u+c*v).
                solutions = [(r, s) for r, s in norm_candidates(n, p)
                             if (r*u+s*v) % mod == 0]
                assert solutions, (p, n, t, u, v)
                total += 1
                wild += p == 3
                mixed += all(r*s != 0 for r, s in solutions)
    print(f"A  CM period elimination mod p^{digits} on {total} marked roots,"
          f" {mixed} requiring both coefficients, {wild} at p=3")
    assert (total, mixed, wild) == (356, 244, 42)


def hensel_tests():
    # At 3 all three elliptic residues coalesce. Perturb a mixed lift
    # of J=-3375 by a prescribed amount and measure the derivative loss.
    p, digits = 3, 18
    mod = p**digits
    t = next(t for t in gaussian_roots(legendre_cm_equation(7, p), p, digits)
             if t[0] % p and t[1] % p)
    num = [256*a for a in poly_product([3, -3, 1], poly_product([3, -3, 1], [3, -3, 1]))]
    den = poly_product([1, -2, 1], [4, -4, 1])
    f = poly_sum(num, [3375*a for a in den])
    derivative = [i*a for i, a in enumerate(f)][1:]
    for m in range(6, 13):
        s = (3*t[0]+3**m, 3*t[1])
        assert min(val(x, p) for x in pair_eval(den, s, mod)) == 0
        loss = min(val(x, p) for x in pair_eval(derivative, s, mod))
        depth = min(val(x, p) for x in pair_eval(f, s, mod))
        assert loss == 5 and depth == m+loss > 2*loss

    # Degree two quotient, including its first derivative at the base.
    def target(s):
        a, b = 2*s-6, (1-s)**2
        return F(256*(a*a-3*b)**3, b*b*(a*a-4*b))

    from verify_averages_and_thresholds import evaluate, phi2
    assert target(0) == 287496 and 287496 % 19 == 7
    assert F(-54, 33)+4+F(1, 2) == F(63, 22)
    for s in (-5, -1, 0, 3, 6, 19, 19**2):
        source = F(evaluate(num, s), evaluate(den, s))
        assert evaluate(phi2(source), target(s)) == 0
    assert vp((target(19)-target(0))/19-287496*F(63, 22), 19) >= 1
    assert vp(target(19)-target(-19), 19) == 1
    print("A  seven wild Legendre perturbations at 3 and seven exact degree-two quotients")


def check_degree_three():
    # Recover symmetric Phi_3 by cancelling poles of Phi_3(j(q),j(q^3)).
    # Every series below includes the shift by q^12 when added to the sum.
    length = 40
    j = [1]+SERIES[:length-1]
    j3 = [j[n//3] if n % 3 == 0 else 0 for n in range(length)]

    def powers(a):
        out = [[1]+[0]*(length-1)]
        for _ in range(4):
            out.append(truncated_product(out[-1], a))
        return out

    x, y = powers(j), powers(j3)
    total, phi = [0]*length, {}

    def add_term(i, k, c):
        phi[i, k] = c
        offset = 12-i-3*k
        for n, a in enumerate(truncated_product(x[i], y[k])[:length-offset]):
            total[n+offset] += c*a

    add_term(4, 0, 1)
    add_term(0, 4, 1)
    for k in reversed(range(4)):
        for i in reversed(range(k+1)):
            c = -total[12-i-3*k]
            add_term(i, k, c)
            if i != k:
                add_term(k, i, c)
    assert not any(total)
    assert [phi[i, 0] for i in range(5)] == poly_product([0, 1],
        poly_product([12288000, 1], poly_product([12288000, 1], [12288000, 1])))
    # The returning CM pair is (0,0). The degree equals the residue
    # characteristic, and the characteristic-zero derivative has loss 3.
    for k in (8, 10, 20):
        t = 3**k-27
        a = F((t+27)*(t+3)**3, t)
        b = F((t+27)*(t+243)**3, t**3)
        assert a.denominator > 1 and b.denominator > 1
        assert sum(c*a**i*b**h for (i, h), c in phi.items()) == 0
        loss = vp(sum(i*c*a**(i-1)*b**h for (i, h), c in phi.items() if i), 3)
        assert loss == vp(phi[1, 0], 3) == 3 and vp(b, 3) == k > 2*loss
        assert vp(a, 3) == k and vp(a, 3) >= vp(b, 3)-loss
    print("A  Phi_3 Fourier identity and three isogeny returns at p=3")


def check_quaternion_signs():
    even = odd = 0
    for p in (3, 7, 11, 19):
        for a, b, c in product((0, 1, 2, p, p*p, 2*p), repeat=3):
            if a == b == c == 0:
                continue
            n = a*a + p*(b*b+c*c)
            assert val(n, p) == min(2*val(a, p), 1+2*min(val(b, p), val(c, p)))
            if val(n, p) % 2:
                odd += 1
            else:
                assert vp(F(n, a*a)-1, p) >= 1
                even += 1
    assert even and odd
    print(f"A  quaternion norm valuation tests: {even} even, {odd} odd")


def check_tensor_rank():
    # Tensor ranks with polynomial multipliers and two-prime products.
    p, size = 1009, 160
    y = [[q.numerator*pow(q.denominator, -1, p) % p for q in f]
         for f in periods(size)]
    squares = [truncated_product(a, b) for a, b in combinations_with_replacement(y, 2)]
    for basis, shifts in ((y, 3), (squares, 1)):
        rows = []
        for left, right in product(basis, repeat=2):
            coeff = truncated_product(left, [(-1)**j*x for j, x in enumerate(right)])
            for k in range(shifts):
                rows.append([0]*k+coeff[:size-k])
        assert rank_mod(rows, p) == len(rows)
    # Specialize i to a square root of -1. Separate a nonreal ray
    # from the degenerate real ray, where the tensor is symmetric.
    i = next(a for a in range(p) if a*a % p == p-1)
    for u, w, expected in ((1+i, 1-i, 16), (1, 1, 10)):
        def scaled(row, t):
            return [x*pow(t, j, p) % p for j, x in enumerate(row)]
        rows = [truncated_product(scaled(a, u), scaled(b, w)) for a, b in product(y, repeat=2)]
        assert rank_mod(rows, p) == expected
    print("A  Taylor ranks 48/48 and 100/100 mod 1009; mixed and real rays 16/10")


def check_monodromy():
    # For R(x)=2*x/(1-p*x*x), every four consecutive translates
    # have nonzero cross-ratio test against the points 0,1,2,3 here.
    for p in (7, 11, 19):
        for x in range(1, 40):
            a, b, c, d = [F(2*t, 1-p*t*t) for t in range(x, x+4)]
            assert 3*(a-c)*(b-d) != 4*(a-d)*(b-c)
    print("B  117 exact cross-ratio tests of the degree-two period map")


def series(count):
    # Integrate the matrix connection directly, without the scalar recurrence.
    y = [[F(1)], [F(0)], [F(0)], [F(1)]]
    for j in range(count-1):
        for f, g in zip(y[:2], y[2:]):
            a = f[j] - (f[j-1] if j else 0)
            b = g[j] - (g[j-1] if j else 0)
            for row, rhs in ((f, a+g[j]), (g, a-b)):
                row.append((rhs+6*j*row[j]-(2*(j-1)*row[j-1] if j else 0))/(4*j+4))
    a, b, c, d = y
    assert [x-z for x, z in zip(convolution(a, d, count), convolution(b, c, count))] == [1]+[0]*(count-1)
    for j in range(1, count):
        for row in y:
            assert (2**(5*j//2)*lcm(*range(1, 2*j+1))) % row[j].denominator == 0
            assert v(row[j].denominator, 2) <= 5*j//2
        assert max(-v(row[j], 2) for row in (a, b)) == (3*j+1)//2 + v(factorial(j), 2)
    assert b[0] == 0 and b[2]-b[1]*a[1] == F(1, 8)
    return y


def residues(row, p):
    return [x.numerator*pow(x.denominator, -1, p) % p for x in row]


def scaled_period(row, p, digits):
    # At pX the nth term has norm <= 2n/p^n for integral X.
    # This decreases with n, so the first omitted order bounds the tail.
    stop = 2*digits+1
    assert len(row) >= stop and 2*stop <= p**(stop-digits)
    return residues([x*p**j for j, x in enumerate(row[:stop])], p**digits)


def pade(y):
    # Construct a small type I row over a finite field. Force a singular
    # specialization at s=3 and verify recovery by taking higher derivatives.
    p, n = 1013, 3
    a = [residues(row, p) for row in y]
    for r in (1, 2):
        base = a if r == 1 else [convolution(u, w, len(u)) for u, w in combinations_with_replacement(a, 2)]
        tensor = [convolution(u, [(-1)**i*t for i, t in enumerate(w)], len(u))
                  for u, w in product(base, repeat=2)]
        assert len(echelon(tensor, p)) == comb(r+3, 3)**2
        if r == 1:
            cols = [[0]*i+u[:len(u)-i] for u in tensor for i in range(n+1)]
    width = len(cols)
    piv = echelon(list(zip(*cols))[:width-1], p)
    coeff = [int(j not in piv) for j in range(width)]
    for j in sorted(piv, reverse=True):
        coeff[j] = -sum(x*b for x, b in zip(coeff, piv[j])) % p
    order = next(i for i, t in enumerate(zip(*cols)) if sum(x*b for x, b in zip(coeff, t)) % p)
    assert order == width-1 == 63
    # D G of the tensor in row-major order, with the second argument -s.
    D = [4, 0, -5, 0, 1]
    edges = []
    for i, j in product(range(4), repeat=2):
        for sign, k in ((1, i), (-1, j)):
            for h in (0, 1):
                num = ([[1, -sign], [1]], [[1, -sign], [-1, sign]])[k//2][h]
                factor = convolution(num, [2, 3*sign, 1])
                col = 4*(2*h+i%2)+j if sign == 1 else 4*i+2*h+j%2
                edges.append((4*i+j, col, [x*sign*pow(2, -1, p) % p for x in factor]))
    q = [convolution(coeff[j:j+n+1], [9, -6, 1]) for j in range(0, width, n+1)]
    evaluations = []
    for j in range(40):
        evaluations.append([sum(t*pow(3, k, p) for k, t in enumerate(row)) % p for row in q])
        if len(echelon(evaluations, p)) == 16:
            break
        u = [[0]*(len(q[0])+3) for _ in q]
        for i, row in enumerate(q):
            for k, x in enumerate(row):
                for h, d in enumerate(D):
                    if k+h:
                        u[i][k+h-1] += (k-j*h)*x*d
        for i, col, factor in edges:
            for k, x in enumerate(convolution(q[i], factor)):
                u[col][k] += x
        q = [[x*pow(j+1, -1, p) % p for x in row] for row in u]
    # Pivot columns of the transpose give the least increasing indices.
    indices = list(echelon(zip(*evaluations), p))
    assert sorted(indices) == list(range(2, 18)) and j == 17
    assert sum(indices)-sum(range(16)) == 2*16
    assert len(echelon(evaluations[:16], p)) < 16 and len(echelon(evaluations, p)) == 16
    print("PF terms:", len(y[0]), "tensor ranks 16/100, Pade order:", order, "rank recovered at j =", j)


def transport(y):
    # Check primitive classes directly in the formal parameter, at terms
    # with growing p-power denominators. The integral differential
    # coefficients are 4^n [X^n] ((1-X)(1-lambda X))^(-1/2).
    def coeff(lam, m):
        a, b = 0, 1
        yield b
        for n in range(1, m+1):
            c, rem = divmod(2*(2*n-1)*(1+lam)*b-16*lam*(n-1)*a, n)
            assert rem == 0
            a, b = b, c
            yield b
    tests = 0
    for p in (3, 7, 11, 19):
        m = (p**(5 if p == 7 else 3)+1)//2
        digits = 8
        mod = p**digits
        A, B, C, D = [sum(scaled_period(row, p, digits)) % mod for row in y]
        prev = None
        for n, (base, moving) in enumerate(zip(coeff(-1, m), coeff(p-1, m))):
            if n and (2*n-1) % p == 0:
                q = p**(1+v(2*n-1, p))
                assert mod % q == 0
                assert (4*prev[1]-4*A*prev[0]-B*base) % q == 0
                assert (moving-4*C*prev[0]-D*base) % q == 0
                tests += 1
            prev = base, moving
    assert 2*tests == 2896
    print("formal primitive congruences:", 2*tests)


def budgets():
    # Each Taylor condition is cleared separately. The archimedean
    # bounds are linear combinations of log 2 and log |zeta|.
    delta = F(1, 10)

    def price(r, log2, ray):
        d = comb(r+3, 3)**2
        harmonic = sum(F(1, j) for j in range(1, 2*r+1))
        a = (F(5, 2)+4*harmonic)*log2+ray
        b = (4+4*harmonic+9*r)*log2+4*ray
        return (d-1)*((d-delta)**2*a/(2*delta)+log2)+delta*b

    def logs(x):
        t = (x-1)/(x+1)
        lo = 2*sum(t**j/j for j in range(1, 41, 2))
        return lo, lo+2*t**41/(41*(1-t*t))

    def log_prime(p):
        a = p.bit_length()-1
        return tuple(a*x+y for x, y in zip(logs(F(2)), logs(F(p, 2**a))))

    lo, hi = logs(F(2))
    assert hi < F(347, 500)
    assert price(1, F(1), F(0)) == F(6447331, 40)
    assert price(1, hi, 0) < 112000
    for r in range(1, 101):
        d = comb(r+3, 3)**2
        assert (d-2*delta)-(d-1+3*delta) == F(1, 2)
        assert 2*price(r, hi, 0) < 500*r*d**4
        for n in (10, 100, 1000):
            m, M = d*(n+1), (d-delta)*n
            assert M.denominator == 1 and m-M == d+delta*n
            assert M*(M-1)/(2*(m-M)) < (d-delta)**2*n/(2*delta)

    ks = {}
    for p in (3, 7, 11, 19, 43, 103):
        low, high = log_prime(p)
        k = 224000//low+1
        assert (k-1)*high <= 224000 < k*low
        ks[p] = k
        # The ray 1+i has L=(log 2)/2. Test both sides of its margin.
        lower, upper = (2*price(1, u, u/2) for u in (lo, hi))
        j = upper//low+1
        assert (j-1)*high < lower < upper < j*low
    assert ks[19] == 76076 and ks[3] == 203894
    # Two inert places, one of exponent one, and a denominator prime to both.
    k = 2*price(2, hi, hi/2)//log_prime(7)[0]+1
    assert k*log_prime(7)[0]+log_prime(3)[0] > 2*price(2, hi, hi/2)
    assert gcd(5, 3*7) == 1 and 3*7 > 5
    print("v2 regression, first k at cutoff 224000:", ks, "100 determinant budgets passed")


def denominator_tests(y):
    # Sort the divided orders independently of their assignment to factors.
    # Test the lcm product and the actual cleared Taylor coefficients.
    def den(n, r):
        return prod(lcm(*range(1, 2*n//a+1)) for a in range(1, 2*r+1))

    for r in (1, 2, 3):
        for parts in combinations_with_replacement(range(10), 2*r):
            assert den(sum(parts), r) % prod(lcm(*range(1, 2*j+1)) for j in parts) == 0
    for r in (1, 2):
        rows = [a[:40] for a in y]
        if r == 2:
            rows = [truncated_product(a, b) for a, b in combinations_with_replacement(rows, 2)]
        for a, b in product(rows, repeat=2):
            row = truncated_product(a, [(-1)**j*t for j, t in enumerate(b)])
            for n, x in enumerate(row):
                assert (2**(5*n//2)*den(n, r)) % x.denominator == 0
                assert val(x.denominator, 2) <= 5*n//2
    print("A  sorted lcm products and 4640 cleared tensor coefficients")


def mul(x, y, m):
    a, b = x
    c, d = y
    return (a*c-b*d) % m, (a*d+b*c) % m


def value(f, x, m):
    out = (0, 0)
    for c in reversed(f):
        a, b = mul(out, x, m)
        out = (a+c) % m, b
    return out


def inverse(x, m):
    a, b = x
    return mul((a, -b), (pow(a*a+b*b, -1, m), 0), m)


def cm_tests(h, y):
    # Lift using the rational function J(s)-1728, never build H(J(s)).
    # Strip content AFTER scaling the coarse variable by p^2.
    # Multiple coarse residue roots can split into simple marked roots.
    digits = 12
    found = []
    for p in (7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79):
        m = p**digits
        a, b = [scaled_period(row, p, digits) for row in y[:2]]
        for n, f in h.items():
            g = shifted(f, 1728)
            if not g[0] or g[0] % (p*p) or pow(-n, (p-1)//2, p) != p-1:
                continue
            g = [c*p**(2*j) for j, c in enumerate(g)]
            scale = gcd(*g)
            g = [c//scale for c in g]

            def equation(x, q):
                s = (p*x[0], p*x[1])
                num = mul(mul(x, value([-24, 16], s, q), q), value([-3, 1], s, q), q)
                den = value([2, -3, 1], s, q)
                w = mul(num, inverse(den, q), q)
                return value(g, mul(w, w, q), q)

            # mod p: g(1296 X^2). For linear g only axes can occur.
            degree = max(j for j, c in enumerate(g) if c % p)
            if not degree:
                continue
            seeds = (product(range(p), repeat=2) if degree > 1 else
                     [(j, 0) for j in range(1, p)]+[(0, j) for j in range(1, p)])
            for x in seeds:
                if x == (0, 0):
                    continue
                z = mul(mul(x, x, p), (1296, 0), p)
                if value(g[:degree+1], z, p) != (0, 0):
                    continue
                der = value([j*g[j] for j in range(1, degree+1)], z, p)
                if der == (0, 0):
                    continue
                inv = inverse(mul(mul((2592, 0), x, p), der, p), p)
                for j in range(2, digits+1):
                    q = p**j
                    u, w = mul(equation(x, q), inv, q)
                    x = (x[0]-u) % q, (x[1]-w) % q
                assert equation(x, m) == (0, 0)
                u, w = mul(value(b, x, m), inverse(value(a, x, m), m), m)
                # Recover a primitive direction BEFORE testing the norm.
                cap = isqrt(4*n//p)
                candidates = [(r, t) for r in range(cap+1) for t in range(-cap, cap+1)
                              if gcd(r, t) == 1 and (r or t > 0) and (r*u+t*w) % m == 0]
                assert len(candidates) == 1
                r, t = candidates[0]
                scale = p*(r*r+t*t)
                assert any(isqrt(4*n-scale*l*l)**2 == 4*n-scale*l*l
                           for l in range(1, isqrt(4*n//scale)+1))
                if r*t:
                    assert (r*u-t*w) % m != 0  # wrong conjugation fails
                found.append((p, n, r, t))
    mixed = [e for e in found if e[2]*e[3]]
    print("CM lifts:", len(found), "sign-sensitive:", len(mixed), "sample:", mixed[:2])
    assert (len(found), len(mixed)) == (2580, 1908)
    # Different coefficients at distinct places, one global product.
    u, w = next((u, w) for u, w in combinations(mixed, 2)
                if u[0] != w[0] and u[1] != w[1] and u[2]*w[3] != u[3]*w[2])
    p, q = u[0], w[0]
    z = (0, p*q)
    r, t = u[2:]
    c, d = w[2:]
    # Evaluate product after collecting the X^2,XY,Y^2 coefficients.
    for prime in (p, q):
        mod = prime**digits
        a, b = [scaled_period(row, prime, digits) for row in y[:2]]
        x = (0, z[1]//prime)
        A, B = value(a, x, mod), value(b, x, mod)
        X = mul(B, (A[0], -A[1]), mod)
        Y = (X[0], -X[1])

        def lin(r, t):
            return (2*(r*X[0]+t*X[1]) % mod, 0)

        terms = [mul(mul(X, X, mod), mul((r, -t), (c, -d), mod), mod),
                 mul(mul(X, Y, mod), (2*(r*c+t*d), 0), mod),
                 mul(mul(Y, Y, mod), mul((r, t), (c, d), mod), mod)]
        lhs = tuple(sum(col) % mod for col in zip(*terms))
        assert lhs == mul(lin(r, t), lin(c, d), mod) and lhs != (0, 0)
        assert v(lhs[0], prime) >= v(lin(*(u if prime == p else w)[2:])[0], prime)
    assert (u, w) == ((7, 36, 2, 1), (11, 56, 2, -1))
    print("two-place product (p, |D|, primitive b,c):", u, w)
    for p in (7, 11, 19):
        for a, b, c in product((0, 1, p, p**2, p**3), repeat=3):
            n = a*a+p*(b*b+c*c)
            if n:
                assert v(n, p) == min(2*v(a, p), 1+2*min(v(b, p), v(c, p)))
                if v(n, p) % 2 == 0:
                    assert v(n-a*a, p) > v(a*a, p)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact arithmetic checks")
    scalar = check_periods()
    check_tensor_rank()
    check_cm_elimination()
    check_quaternion_signs()
    hensel_tests()
    check_degree_three()
    check_monodromy()
    budgets()
    y = series(132)
    assert all(f == g[:len(f)] for f, g in zip(scalar, y))
    transport(y)
    denominator_tests(y)
    pade(y)
    cm_tests(class_polys(360), y)
    print("PASS: G-function finite checks")


if __name__ == "__main__":
    main()
