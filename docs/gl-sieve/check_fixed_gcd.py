"""Fixed-gcd checks over Q and Q(sqrt(5)), including cancellation and residue controls.

Run from this directory: python3 -I check_fixed_gcd.py
"""

from decimal import Decimal, localcontext
from itertools import combinations
from math import ceil, exp, gcd, isqrt, log, sqrt
from pathlib import Path
from runpy import run_path

COLUMNS = (53, 57, 61, 69, 73)
GCD_NORMS = (1, 5)
P = 52**2
NU = RHO = 0.01
ALPHA = 1.5
WEIGHT_SCALE = 10**12


def chi5(n):
    return (0, 1, -1, -1, 1)[n % 5]


def ideal_counts(limit):
    # zeta_k = zeta * L(chi5) gives the unrestricted counts by norm.
    total = [0] * (limit + 1)
    for d in range(1, limit + 1):
        sign = chi5(d)
        if sign:
            for n in range(d, limit + 1, d):
                total[n] += sign

    # Squarefree ideals have Euler factors (1+z)^2, 1+z^2, 1+z
    # at split, inert, ramified primes, with z recording the p-exponent.
    smallest = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if smallest[p] == p:
            for n in range(p * p, limit + 1, p):
                if smallest[n] == n:
                    smallest[n] = p
    squarefree = [0] * (limit + 1)
    squarefree[1] = 1
    for n in range(2, limit + 1):
        p = smallest[n]
        m = n // p
        power = 1
        while m % p == 0:
            m //= p
            power += 1
        if power == 1:
            squarefree[n] = squarefree[m] * (1 + chi5(p))
        elif power == 2 and p != 5:
            squarefree[n] = squarefree[m]
    return total, squarefree


def row_counts(limit, cutoff, total, squarefree):
    # a = h v^2, with h squarefree and N(h) > cutoff.
    rows = [0] * (limit + 1)
    for t in range(1, isqrt(limit) + 1):
        if total[t]:
            t_squared = t * t
            for h in range(cutoff + 1, limit // t_squared + 1):
                rows[h * t_squared] += total[t] * squarefree[h]
    return rows


def residue_table(m):
    primes = [p for p in range(2, m + 1) if m % p == 0 and
              all(p % d for d in range(2, isqrt(p) + 1))]
    table = [1] * m
    for p in primes:
        assert m % (p * p) and p % 2
        for a in range(m):
            value = pow(a, (p - 1) // 2, p)
            table[a] *= -1 if value == p - 1 else value
    return table


def scaled_weight(n, m_rows):
    """Approximate WEIGHT_SCALE * W(n/M) to within one integer unit on the open support."""
    # W(x) = exp(81/56 - 1/(1-u^2)), u=(10x-15)/9.
    m2 = m_rows * m_rows
    den = 81 * m2 - 25 * (2*n - 3*m_rows)**2
    numerator = 81 * (den - 56 * m2)
    denominator = 56 * den
    assert denominator > 0
    if numerator < -30 * denominator:
        return 0  # exp(-30) * 10^12 < 1.
    with localcontext() as ctx:
        ctx.prec = 36
        # The exact exponent lies in [-30, 1/2]. Division and Decimal.exp
        # round to nearest, with absolute errors below 10^-33 here.
        exponent = Decimal(numerator) / Decimal(denominator)
        return int((exponent.exp() * WEIGHT_SCALE).to_integral_value())


def single_row_form(signs, coefficients, excluded):
    terms = [z * sign for z, sign in zip(coefficients, signs)]
    diagonal = sum(term**2 for term in terms)
    shared = sum(terms[i] * terms[j] for i, j in excluded)
    return sum(terms)**2 - diagonal - 2 * shared


def check(g_norm, cutoff, total, squarefree, tables):
    n_cols = g_norm * P
    m_rows = 18 * n_cols
    scale = 2 * m_rows * n_cols
    # Check both endpoints of (10) exactly for nu = 1/100.
    assert NU == 1/100
    assert n_cols**200 * (m_rows * n_cols) <= (cutoff * m_rows)**100
    assert cutoff**100 * (m_rows * n_cols) <= m_rows**100
    limit = 12 * m_rows // 5
    counts = row_counts(limit, cutoff, total, squarefree)
    rows = []
    admitted = rejected = nonsquarefree = 0
    for n in range(1, limit + 1, 2):
        if gcd(n, g_norm) != 1:
            continue
        if not (3 * m_rows < 5 * n < 12 * m_rows):
            continue
        admitted += counts[n]
        rejected += total[n] - counts[n]
        nonsquarefree += counts[n] - (squarefree[n] if n > cutoff else 0)
        if counts[n]:
            smooth = scaled_weight(n, m_rows)
            signs = [tab[n % m] for m, tab in zip(COLUMNS, tables)]
            rows.append((counts[n] * smooth, signs))
    assert min(admitted, rejected, nonsquarefree) > 0

    matrix = [[0] * len(COLUMNS) for _ in COLUMNS]
    pairs = list(combinations(range(len(COLUMNS)), 2))
    excluded = [(i, j) for i, j in pairs if gcd(COLUMNS[i], COLUMNS[j]) != 1]
    assert [(COLUMNS[i], COLUMNS[j]) for i, j in excluded] == [(57, 69)]
    for i, j in pairs:
        if (i, j) not in excluded:
            entry = sum(w * signs[i] * signs[j] for w, signs in rows)
            matrix[i][j] = matrix[j][i] = entry

    # Independent ordering of the sums: remove the diagonal and the shared prime.
    z = (1, -2, 3, 2, -1)
    row_form = sum(w * single_row_form(signs, z, excluded) for w, signs in rows)
    pair_form = 2 * sum(z[i] * z[j] * matrix[i][j] for i, j in pairs)
    assert row_form == pair_form
    # Each off-diagonal entry has absolute rounding error at most admitted
    # in scaled units. Hermitian norm <= maximum absolute row sum.
    lower = max(abs(matrix[i][j]) for i, j in pairs) - admitted
    upper = max(sum(map(abs, row)) for row in matrix) + (len(COLUMNS) - 1) * admitted
    assert 0 < lower <= upper <= m_rows * WEIGHT_SCALE
    rhs = scale**RHO * (m_rows + P + sqrt(m_rows)*cutoff**(ALPHA-0.5) + P*sqrt(m_rows/cutoff))
    rhs *= WEIGHT_SCALE  # Only the reported ratios need floating-point powers.
    print(f"G={g_norm} K={cutoff} ideals kept={admitted} excluded by K={rejected} "
          f"kept with square factor={nonsquarefree} norm/RHS in [{lower/rhs:.6g}, {upper/rhs:.6g}]")


def rational_cancellation_check():
    # The fixed smooth majorant equals the shell indicator at these grid points.
    p_scale = 16_384
    n_cols = p_scale
    m_rows = 2 * n_cols
    cutoff = 3 * n_cols // 4
    assert m_rows < 65_536
    assert n_cols**2000 * (m_rows*n_cols) <= (cutoff*m_rows)**1000
    assert cutoff**1000 * (m_rows*n_cols) <= m_rows**1000
    limit = 2 * m_rows
    factors = [[] for _ in range(limit + 1)]
    kernel = [1] * (limit + 1)
    for p in range(2, limit + 1):
        if factors[p]:
            continue
        for n in range(p, limit + 1, p):
            factors[n].append(p)
        power = p
        while power <= limit:
            for n in range(power, limit + 1, power):
                kernel[n] = kernel[n] // p if kernel[n] % p == 0 else kernel[n] * p
            power *= p
    columns = [b for b in range(p_scale + 1, 2*p_scale + 1) if b % 8 == 1 and kernel[b] == b]
    rows = [a for a in range(m_rows, 2*m_rows + 1) if a % 2 and kernel[a] > cutoff]
    # Two dense bit vectors per prime, in the same order of eligible rows.
    live_digits = bytes.maketrans(bytes([0, 1, 2]), b'011')
    negative_digits = bytes.maketrans(bytes([0, 1, 2]), b'001')
    prime_bits = {}
    for p in sorted({p for b in columns for p in factors[b]}):
        legendre = bytearray([2]) * p
        legendre[0] = 0
        for x in range(1, (p+1)//2):
            legendre[x*x % p] = 1
        symbols = bytes(legendre[a % p] for a in rows)
        prime_bits[p] = (int(symbols.translate(live_digits), 2),
                         int(symbols.translate(negative_digits), 2))
    bits = []
    for b in columns:
        live = (1 << len(rows)) - 1
        negative = 0
        for p in factors[b]:
            local_live, local_negative = prime_bits[p]
            live &= local_live
            negative ^= local_negative
        bits.append((live, negative & live))
    signed = absolute_entries = unsigned_rows = 0
    for i, b in enumerate(columns):
        live_b, negative_b = bits[i]
        for j in range(i):
            if gcd(b, columns[j]) != 1:
                continue
            live_c, negative_c = bits[j]
            common = live_b & live_c
            live_count = common.bit_count()
            different = ((negative_b ^ negative_c) & common).bit_count()
            entry = live_count - 2*different
            signed += 2*entry
            absolute_entries += 2*abs(entry)
            unsigned_rows += 2*live_count
    # z_b=1. Even summing the absolute values of the fully evaluated pair
    # kernels must lose here. Replacing the character by its modulus is worse.
    rhs = len(columns) * (2*m_rows*n_cols)**0.001 * (
        m_rows + p_scale + sqrt(m_rows)*cutoff**(0.5 + 1/32) + p_scale*sqrt(m_rows/cutoff))
    print(f"Q, P={p_scale}, {len(columns)} columns, {len(rows)} rows: signed={signed}, "
          f"absolute kernels={absolute_entries}, unsigned rows={unsigned_rows}, RHS={rhs:.3f}")
    assert abs(signed) < rhs < absolute_entries <= unsigned_rows


def dual_residue_check():
    # Import the sibling by path so that python3 -I works from any directory.
    mellin = run_path(str(Path(__file__).with_name("check_archimedean.py")))
    phi = (1 + sqrt(5)) / 2
    residue = 2*log(phi)/sqrt(5)
    c1 = -2*residue*exp(1/4)
    first_moment = residue*exp(1/16)/2
    # k=Q(sqrt(5)), g above 5, b and c the two primes over 29, e=(2)g.
    n_cols, m_rows, cutoff, p_scale, e_norm = 120, 180, 100, 24, 20
    assert n_cols**2 * (m_rows*n_cols)**0.01/m_rows <= cutoff <= m_rows/(m_rows*n_cols)**0.01
    upper = 2*p_scale*sqrt(e_norm/m_rows)*(2*m_rows*n_cols)**0.08
    assert 29 < upper < 29**2
    v = sqrt(e_norm*29**2/m_rows)
    outer = m_rows/(29*e_norm)
    for limit, step in ((900, 0.09), (2400, 0.06)):
        counts = mellin["abelian_counts"](limit, (mellin["char5"],))
        coprime = [count if n % 29 else 0 for n, count in enumerate(counts)]
        (lhs,), _ = mellin["square_sums"](5, 2, 0, coprime, step, (v,))
        direct, secondary = mellin["square_sums"](5, 2, 0, counts, step, (v, v/29, v/29**2))
        # For the three retained divisors the Möbius weights are +1,-1,-1.
        # The last divisor keeps its original sum. Secondary tails are retained.
        without_constant = first_moment*v*(1 - 2/29) + secondary[0] - 2*secondary[1] + direct[2]
        correct_error = outer*abs(lhs - (without_constant - c1))
        omitted_error = outer*abs(lhs - without_constant)
        print(f"Q(sqrt(5)) dual block, n<={limit}, mesh={step}: "
              f"error={correct_error:.3g}, omitting c1={omitted_error:.10f}")
        assert correct_error < 1e-8 and omitted_error > 0.3


if __name__ == "__main__":
    assert all(P < m*m <= 2*P and m % 4 == 1 and gcd(m, 5) == 1 for m in COLUMNS)
    largest_m = 18 * max(GCD_NORMS) * P
    limit = 12 * largest_m // 5
    total, squarefree = ideal_counts(limit)
    assert row_counts(limit, 0, total, squarefree) == total
    tables = [residue_table(m) for m in COLUMNS]
    for g_norm in GCD_NORMS:
        n_cols = g_norm * P
        m_rows = 18 * n_cols
        k_min = ceil(n_cols**2 * (m_rows * n_cols)**NU / m_rows)
        for cutoff in (k_min, n_cols // 3):
            check(g_norm, cutoff, total, squarefree, tables)
    rational_cancellation_check()
    dual_residue_check()
