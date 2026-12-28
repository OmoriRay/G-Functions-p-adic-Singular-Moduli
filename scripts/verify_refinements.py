"""Exact checks of the refined determinant, orbit, packing and branch arguments."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, gcd, lcm, prod

from verify_averages_and_thresholds import convolution, depths, H, rank_mod, v
from verify_gfunction_bounds import (
    gaussian_roots, legendre_cm_equation, norm_candidates, pair_eval, pair_mul,
    periods, residues, scaled_period,
)

FIELDS = (1, 2, 3, 7, 11, 19, 43, 67, 163)
PRIMES = (7, 11, 19, 23, 31, 59)


def log_bounds(x):
    def part(y):
        u = (y-1)/(y+1)
        low = 2*sum(u**j/j for j in range(1, 41, 2))
        return low, low+2*u**41/(41*(1-u*u))

    j = x.bit_length()-1
    return tuple(j*t+s for t, s in zip(part(F(2)), part(F(x, 2**j))))


def dimension(r):
    return sum((j+1)**2*(r-j+1)**2 for j in range(r+1))


def price(r, log2, ray):
    d, delta = dimension(r), F(1, 10)
    h = sum(F(1, j) for j in range(1, 2*r+1))
    a = (F(5, 2)+2*h)*log2+ray
    b = (4+2*h+9*r)*log2+4*ray
    box = ((d-delta)**2*a-F(5, 2)*(d-1-2*delta)*log2)/(2*delta)
    return (d-1)*(box+log2)+delta*b


def cutoffs():
    lo, hi = log_bounds(2)
    assert F(69314718, 10**8) < lo < hi < F(69314719, 10**8)
    assert log_bounds(163)[1] < F(5093751, 10**6)
    assert (price(1, 1, 0), price(1, 0, 1)) == (F(457101, 40), F(8739, 4))
    assert (price(2, 1, 0), price(2, 0, 1)) == (F(75038197, 60), F(3792401, 20))
    assert 15841 < 2*price(1, lo, 0) < 2*price(1, hi, 0) < 15842
    assert 2699627 < 2*price(2, lo, log_bounds(163)[0]/2)
    assert 2*price(2, hi, log_bounds(163)[1]/2) < 2700000
    for p, k in ((3, 14421), (19, 5381)):
        lower, upper = log_bounds(p)
        assert (k-1)*upper < 15842 < k*lower
    # One small exponent, t = p^k q/5. The neighboring k below the
    # threshold fails even using the upper enclosure for the local sum.
    for a in FIELDS:
        p, q = [p for p in PRIMES if inert(a, p)][:2]
        nu = 1 if a == 1 else 2
        for primes in ((p,), (p, q)):
            r = nu*len(primes)
            bounds = [2*price(r, x, y/2) for x, y in zip((lo, hi), log_bounds(a))]
            extra = log_bounds(q) if len(primes) == 2 else (0, 0)
            low, high = log_bounds(p)
            k = (bounds[1]-extra[0])//low+1
            assert (k-1)*high+extra[1] < bounds[0] <= bounds[1] < k*low+extra[0]
            if len(primes) == 2:
                assert (k*high+extra[1])/2 < price(r, lo, log_bounds(a)[0]/2)+extra[0]
    for r in range(1, 101):
        d = dimension(r)
        assert d < comb(r+3, 3)**2
        for n in (10, 100, 1000):
            m = (10*d-1)*n//10
            # Sum the saved exponents without iterating up to m.
            saved = F(5, 2)*(m*n-n*(n+1)//2)
            cost = d*sum((5*j+1)//2 for j in range(n+1))
            leading = F(5, 4)*(d-1-F(1, 5))*n*n
            assert 0 < leading-(saved-cost) <= 4*d*n
            assert m-n//10-((d-1)*n+3*n//10) == n//2
    print("A/B  100 reduced budgets, 18 adjacent margins, first exponents at 3 and 19")


def tensor(rows, r, size, p):
    # Column indices in row-major order are 0,1,0,1.
    monomials = {}
    for indices in combinations_with_replacement(range(4), r):
        terms = [1]
        for index in indices:
            terms = [x % p for x in convolution(terms, rows[index], size)]
        monomials[indices] = terms
    return monomials


def divided_operators():
    # Compute V_n = d_lambda^n Y^(n) Y^-1/n! as a polynomial matrix.
    # The degrees are at most n, so no values of lambda need be sampled.
    matrix = [[[F(i == j)] for j in range(2)] for i in range(2)]
    mutations = 0
    for n in range(1, 51):
        updated = [[[F(0)]*(n+1) for _ in range(2)] for _ in range(2)]
        for i, j in product(range(2), repeat=2):
            for k, x in enumerate(matrix[i][j]):
                # d V' - (n-1)d' V, followed by right multiplication
                # of V by d M, where d=lambda^2-lambda.
                updated[i][j][k] += (n-1-k)*x/n
                updated[i][j][k+1] += (k-2*(n-1))*x/n
                updated[i][0][k+1] -= x/(2*n)
                updated[i][1][k+j] += x/(2*n)
        matrix = updated
        den = lcm(*(x.denominator for row in matrix for entry in row for x in entry))
        assert (2**(4*n)*lcm(*range(1, n+1))) % den == 0
        mutations += (2**(4*n)*lcm(*range(1, n))) % den != 0
    assert mutations > 0
    print(f"A/B  50 polynomial divided derivatives, {mutations} shortened lcm mutations rejected")


def column_tests():
    count = clear = 0
    y = periods(80)
    for a in FIELDS:
        p = next(q for q in (1009, 1013, 1019, 1021, 1031, 1033, 1039)
                 if pow(-a, (q-1)//2, q) == 1)
        root = next(i for i in range(1, p) if (i*i+a) % p == 0)
        for r in (1, 2):
            def side(s):
                rows = [[x*pow(s, j, p) % p for j, x in enumerate(residues(row, p))]
                        for row in y]
                return tensor(rows, r, 80, p)

            left, right = side(1+root), side(1-root)
            keys = {(u, w) for u, w in product(left, right)
                    if sum(i % 2 for i in u+w) == r}
            assert len(keys) == dimension(r)
            for u, w in keys:
                for j in range(2*r):
                    k = list(u+w)
                    k[j] ^= 2
                    assert (tuple(sorted(k[:r])), tuple(sorted(k[r:]))) in keys
            rows = [convolution(left[u], right[w], 80) for u, w in keys]
            assert rank_mod(rows, p) == dimension(r)
            count += 1
    assert [dimension(r) for r in range(1, 5)] == [8, 34, 104, 259]
    # Check the stronger common denominator and every position of a
    # degree-ten row in the first 80 Taylor conditions.
    for row in y:
        for j, x in enumerate(row):
            assert (2**(5*j//2)*lcm(*range(1, j+1))) % x.denominator == 0
    for r in (1, 2):
        den = [prod(lcm(*range(1, n//j+1)) for j in range(1, 2*r+1)) for n in range(80)]
        for parts in combinations_with_replacement(range(15), 2*r):
            assert den[sum(parts)] % prod(lcm(*range(1, j+1)) for j in parts) == 0
        factors = [convolution(*pair, 80) for pair in combinations_with_replacement(y, 2)] if r == 2 else y
        for u, w in product(factors, repeat=2):
            series = convolution(u, [(-1)**j*x for j, x in enumerate(w)], 80)
            for n, x in enumerate(series):
                for j in range(min(11, 80-n)):
                    l = n+j
                    exponent = (5*(10-j)+1)//2+5*max(l-10, 0)//2
                    assert (den[l] << exponent) % x.denominator == 0
                    clear += 1
    # Losing the column restriction's unit pivot, or omitting the input
    # weights at l=n, invalidates the determinant or the clearing.
    assert y[0][0]*y[1][0] == 0 and y[0][0]*y[3][0] == 1
    assert (y[0][10]*lcm(*range(1, 11))*lcm(*range(1, 6))).denominator > 1
    print(f"A/B  {count} closed tensor ranks, {clear} weighted convolution entries")


def inert(a, p):
    return p % 4 == 3 and pow(-a, (p-1)//2, p) == p-1


def descent():
    digits, tests = 9, 0
    series = periods(2*digits+1)
    assert not inert(2, 11) and not inert(3, 3) and not inert(2, 5)
    for a in FIELDS:
        primes = [p for p in PRIMES if inert(a, p)][:2]
        assert len(primes) == 2
        scale = prod(primes)
        data = []
        for p in primes:
            n, m = 2*p+1, p**digits
            # sqrt(-a) maps to i times a square root of a.
            root = next(j for j in range(1, p) if (j*j-a) % p == 0)
            for _ in range(4):
                root = (root-(root*root-a)*pow(2*root, -1, m)) % m
            assert (root*root-a) % m == 0
            f = legendre_cm_equation(n, p)
            t = next(t for t in gaussian_roots(f, p, digits) if t[0] % p and t[1] % p)
            data.append((p, n, m, root, f, t))

        # A single primitive direction matches both marked roots modulo p^digits.
        M = scale**digits
        h = l = 0
        for p, n, m, root, f, t in data:
            multiple = M//m*pow((M//m)*(scale//p), -1, m)
            h += t[0]*multiple
            l += t[1]*multiple*pow(root, -1, m)
        h, l = h % M, l % M
        while gcd(h, l) > 1 or (a % 4 == 3 and h % 2 == l % 2):
            h += M
        for p, n, m, root, f, t in data:
            z = (h*(scale//p) % m, l*root*(scale//p) % m)
            assert z == t and pair_eval(f, z, m) == (0, 0)
            A, B = (pair_eval(scaled_period(row, p, digits), z, m) for row in series[:2])
            u, w = pair_mul(B, (A[0], -A[1]), m)
            b, c = next((b, c) for b, c in norm_candidates(n, p)
                        if b*c and (b*u+c*w) % m == 0)
            assert (b*u-c*w) % m != 0
            # For U=u+iw, V=u-iw, the relative norm has a minus sign
            # after evaluating (U-V)^2. The wrong sign must fail.
            assert 4*(b*b*u*u-c*c*w*w) % m == 0
            assert 4*(b*b*u*u+c*c*w*w) % m != 0
            assert (b*u+c*(w+p)) % m != 0
            tests += 1
    print(f"A/B  {len(FIELDS)} quadratic rays, {tests} mixed CM lifts, conjugation and norm mutations")


def sphere_tests():
    checked = altered = 0
    # Translate the Q=constant plane through w in the explicit order at 13.
    def norm(x, y, z):
        return 7*x*x+2*x*z+15*z*z+52*y*(y+z)

    for i, j, k in product(range(-3, 4), repeat=3):
        a, b, c = 7, 1, 15
        d, e = 7*i+k, i+15*k+26*j
        D = a*c-b*b
        for x, y in product(range(-3, 4), repeat=2):
            change = norm(i+x, j, k+y)-norm(i, j, k)
            lhs = (D*y+a*e-b*d)**2+D*(a*x+b*y+d)**2
            rhs = (a*e-b*d)**2+D*d*d
            assert lhs-rhs == a*D*change
            altered += (D*y+a*e+b*d)**2+D*(a*x+b*y+d)**2-rhs != a*D*change
            checked += 1
    assert altered > checked//2
    # Primitive representations with a common slope. D=1 allows orthogonal pairs.
    groups = {}
    for D in (1, 2, 3, 5, 7, 13, 26, 163):
        for x, y in product(range(-20, 21), repeat=2):
            if gcd(x, y) != 1:
                continue
            m = x*x+D*y*y
            z = x*pow(y, -1, m) % m
            assert (z*z+D) % m == 0
            group = groups.setdefault((D, m, z), [])
            for u, w in group:
                det = x*w-y*u
                assert det == 0 or (D == 1 and abs(det) == m and x*u+y*w == 0)
            group.append((x, y))
            assert len(group) <= 4
    assert max(map(len, groups.values())) == 4
    print(f"C  {checked} completed squares, {altered} sign mutations detected, {len(groups)} slope classes")


def moments():
    tests = rejected = 0
    for p, residue in ((13, 5), (19, 7)):
        for Y in (8, 16, 32, 64, 128, 256, 360):
            means = []
            for n in range(Y//2+1, Y+1):
                if n % 4 not in (0, 3):
                    continue
                values = depths(H(-n), 2*residue+p, 2, p)
                means.append(sum(min(vp, F(2)) for vp in values)/len(values))
            for q in range(1, 7):
                assert sum(w**q for w in means) <= max(means)**(q-1)*sum(means)
                # Replacing the maximum by the mean reverses this estimate
                # on nonconstant samples for q>1.
                rejected += sum(w**q for w in means) > (sum(means)/len(means))**(q-1)*sum(means)
                tests += 1
                # Cubing removes the fractional exponent in both ranges.
                if p <= Y:
                    assert F(1, Y**3) <= F(1, p**2)
                    assert F(Y**3, p**3)*F(1, p**(q-1)) == F(Y**3, p**(q+2))
                else:
                    assert F(Y, p)+1 < 2
                assert q >= F(q+2, 3)
    assert rejected > 0
    print(f"C  {tests} dyadic moment tests, q=1 through 6, {rejected} mean mutations rejected")


def exceptional_union():
    # At the bad prime 7 the two places of a single non-CM center
    # can detect disjoint exceptions in the same field (d = -3).
    p, k = 7, 12
    assert H(-3) == (0, 1) and H(-12) == (-54000, 1)
    # 2X(X-54000)+7^12 is primitive, irreducible and nonmonic.
    assert 54000**2 < 2*p**k and 54000 % p
    places = []
    for z in (0, 54000):
        derivative = 4*z-108000
        x = z-p**k*pow(derivative, -1, p)
        assert (2*x*(x-54000)+p**k) % p**(k+1) == 0
        places.append({n for n, root in ((3, 0), (12, 54000))
                       if p**v(x-root, p) > n})
    assert places == [{3}, {12}]
    assert max(map(len, places)) < len(set.union(*places)) == sum(map(len, places))
    print("D  Two bad places, two disjoint same-field exceptions")


def critical_paths():
    def point(h, l):
        assert 0 < h < l and h % 91 == 0 and gcd(h, l) == gcd(l, 182) == 1
        a, b, f = l*l-52*h*h, 2*h*l, l*l+52*h*h
        x, y, z = a-2*b, -7*b, 14*b
        assert gcd(x, y, z) == 1 and (7*x+z) % 13
        n = 7*x*x+2*x*z+15*z*z+52*y*(y+z)
        assert n == 7*f*f and 7*l**4 <= n <= 7*53**2*l**4
        return n, F(b, a)

    trials = 0
    for A, length in ((F(1, 2), 36), (F(3, 5), 9), (F(1), 4)):
        h, l, last = 91, 183, 0
        for step in range(length):
            n, slope = point(h, l)
            base, target = 13**A.denominator, n**A.numerator
            k = 0
            while base**k < target:
                k += 1
            assert base**(k-1) < target <= base**k
            options = []
            for j in (k+1, k+2):
                T = 7*13**j
                sign = 1 if 2*h <= l else -1
                start = (2*T+l-1)//l
                residue = -sign*T*pow(h, -1, l) % l
                residue += l*((1-residue)*pow(l, -1, 182) % 182)
                den = start+(residue-start) % (182*l)
                num, rem = divmod(h*den+sign*T, l)
                assert rem == 0 and den % 182 == 1 and 2*T <= den*l < 2*T+182*l*l
                size, direction = point(num, den)
                assert size > 13**6*n and j > last
                assert v(slope-direction, 13) == v(l*num-h*den, 13) == j
                assert base**(1+j) > target and 2*T <= den*l < 3*T
                assert (den+1) % 182 != 1 and v(l*(num+1)-h*den, 13) != j
                options.append((num, den, j))
                trials += 1
            (x, y, j), (u, w, _) = options
            assert v(x*w-y*u, 13) == j
            h, l, last = options[step % 2]
    levels = 0
    for e, p, start in product(range(1, 4), (2, 3), (0, 2, 5)):
        # Base-p digits model a totally ramified extension of index e.
        # Differences from zero range over all possible nonzero differences.
        sample = [i*p**(start*e) for i in range(p**(2*e+1))]
        cells = {F(v(i, p), e) for i in sample[1:]}
        assert len(cells) == 2*e+1 and min(cells) == start and max(cells) == start+2
        mod = p**((start+2)*e+1)
        assert len({i % mod for i in sample}) == len(sample)
        assert len({i % (mod//p) for i in sample}) < len(sample)
        levels += 1
    print(f"D  {trials} rational conic steps including 72 critical steps, {levels} packing intervals")


def branches():
    # [diag(2,1/2), U(x)] = U(3x). In a triangular model of
    # iterated integration, each commutator loses a filtration step.
    def mul(a, b):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]

    def commutator(g, h):
        a, b = g
        c, d = h
        return mul(mul(mul(a, c), b), d), mul(mul(mul(c, a), d), b)

    def triangular(m, start):
        def matrix(sign):
            return [[int(i == j)+sign*int(j == i+1 and i % 2 == start)
                     for j in range(m)] for i in range(m)]
        return matrix(1), matrix(-1)

    diag = ([[2, 0], [0, F(1, 2)]], [[F(1, 2), 0], [0, 2]])
    for m in range(2, 10):
        g = triangular(m, 0)
        h = triangular(m, 1)
        shear = triangular(2, 0)
        for depth in range(2, m+1):
            h = commutator(g if depth % 2 == 0 else triangular(m, 1), h)
            shear = commutator(diag, shear)
            assert all(h[0][i][j] == int(i == j) for i, j in product(range(m), repeat=2)
                       if j-i < depth)
            assert shear[0] == [[1, 3**(depth-1)], [0, 1]]
        assert shear[0][0][1] != 0 and shear[0] != commutator(diag, diag)[0]
    print("E  36 commutator comparisons through filtration length 8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact arithmetic checks")
    cutoffs()
    divided_operators()
    column_tests()
    descent()
    sphere_tests()
    moments()
    exceptional_union()
    critical_paths()
    branches()
    print("PASS: refined estimates and mutations")
