"""Second Poisson formula in four number fields, using only the standard library.

Run from this directory: python3 -I check_archimedean.py
"""
import cmath
import math

# Lanczos' g=7 approximation to Gamma (double precision).
LANCZOS = (0.99999999999980993, 676.5203681218851, -1259.1392167224028,
           771.3234287776531, -176.6150291621406, 12.507343278686905,
           -0.13857109526572012, 9.984369578019572e-6, 1.5056327351493116e-7)


def gamma(z):
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * gamma(1-z))
    z -= 1
    partial = LANCZOS[0] + sum(c/(z+j) for j, c in enumerate(LANCZOS[1:], 1))
    t = z + 7.5
    return math.sqrt(2*math.pi) * t**(z+0.5) * cmath.exp(-t) * partial


def char5(n):
    return (0, 1, -1, -1, 1)[n % 5]


def char_minus20(n):
    return (0, 1, 0, -1)[n % 4] * char5(n)


# The even cubic character modulo 7 with chi(3) = exp(2*pi*i/3).
omega = complex(-0.5, math.sqrt(3)/2)
character7 = {pow(3, j, 7): (1, omega, omega.conjugate())[j % 3] for j in range(6)}


def char7(n):
    return character7.get(n % 7, 0)


def bar_char7(n):
    return char7(n).conjugate()


def abelian_counts(limit, characters):
    # Dirichlet coefficients of zeta times the product of the indicated L-functions.
    counts = [0] + [1] * limit
    for chi in characters:
        previous = counts
        counts = [0] * (limit+1)
        for d in range(1, limit+1):
            for m in range(1, limit//d+1):
                counts[m*d] += chi(d)*previous[m]
    assert all(abs(value-round(value.real)) < 1e-8 for value in counts)
    return [round(value.real) for value in counts]


def pure_cubic_counts(limit):
    # Integer basis 1, a, a^2. Each distinct prime ideal supplies one
    # geometric series at its norm, regardless of ramification index.
    prime = bytearray([1]) * (limit + 1)
    counts = [0] * (limit + 1)
    counts[1] = 1
    for p in range(2, limit + 1):
        if not prime[p]:
            continue
        for n in range(p*p, limit + 1, p):
            prime[n] = 0
        if p in (2, 3):
            degrees = (1,)  # x^3-2 has one triple root.
        else:
            roots = sum(pow(r, 3, p) == 2 for r in range(p))
            degrees = {0: (3,), 1: (1, 2), 3: (1, 1, 1)}[roots]
        for f in degrees:
            norm = p**f
            for m in range(1, limit//norm + 1):
                counts[m*norm] += counts[m]
    return counts


def square_sums(discriminant, r1, r2, counts, step, scales):
    a = math.sqrt(2**r1 * abs(discriminant) / (2*math.pi)**(r1 + 2*r2))
    def multiplier(z):
        return (a**(2*z-1) * (gamma(z/2)/gamma((1-z)/2))**r1
                * (gamma(z)/gamma(1-z))**r2)

    sigma = 2.7
    logs = [(math.log(n), count*n**(-sigma)) for n, count in enumerate(counts) if count]
    lhs = [0.0 for _ in scales]
    dual = [0.0 for _ in scales]
    for i in range(1 + round(38 / step)):
        t = i * step
        s = complex(sigma, t)
        dirichlet = sum(weight*cmath.exp(complex(0, -t*u)) for u, weight in logs)
        # W(t) = pi^(-1/2) exp(-log(t)^2), W-hat(z) = exp(z^2/4).
        def mellin_f(z):
            return 0.5 * multiplier(z/2) * cmath.exp((1-z/2)**2/4)
        mf = mellin_f(s)
        mj = multiplier(s) * mellin_f(1-s)
        weight = step/math.pi * (0.5 if i == 0 else 1)
        for j, u in enumerate(scales):
            lhs[j] += weight*(dirichlet*mf*u**s).real
            dual[j] += weight*(dirichlet*mj*u**(1-s)).real
    return lhs, dual


def check(name, discriminant, r1, r2, counts, residue, step):
    scales = (0.6, 1.0, 2.4)
    lhs, dual = square_sums(discriminant, r1, r2, counts, step, scales)
    limit = len(counts) - 1
    half_moment = 0.5*math.exp(1/16)
    expected = -2**(r1+r2-1) * residue * math.exp(1/4)
    for u, total, remainder in zip(scales, lhs, dual):
        found = total - u*residue*half_moment - remainder
        print(f'{name}, n<={limit}, dt={step}, U={u}: constant {found:.10f}, expected {expected:.10f}, difference {abs(found-expected):.2g}')
        assert abs(found-expected) < 2e-8


def main():
    for cutoff, mesh in ((600, 0.1), (1800, 0.07)):
        phi = (1+math.sqrt(5))/2
        check('Q(sqrt(5))', 5, 2, 0, abelian_counts(cutoff, (char5,)), 2*math.log(phi)/math.sqrt(5), mesh)
        check('Q(sqrt(-5))', -20, 0, 1, abelian_counts(cutoff, (char_minus20,)), 2*math.pi/math.sqrt(20), mesh)
        # Field Q(zeta_7)^+, residue |L(1,chi)|^2 by finite Fourier summation.
        frequency = sum(char7(a)*math.log(2*math.sin(math.pi*a/7)) for a in range(1, 7))
        check('Q(zeta_7)^+', 49, 3, 0, abelian_counts(cutoff, (char7, bar_char7)), abs(frequency)**2/7, mesh)
        a = 2**(1/3)
        residue = 2*math.pi*math.log(1+a+a*a)/math.sqrt(108)
        check('Q(cuberoot(2))', -108, 1, 1, pure_cubic_counts(3 * cutoff), residue, mesh)


if __name__ == '__main__':
    main()
