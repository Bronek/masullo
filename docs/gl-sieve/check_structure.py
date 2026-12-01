"""Exact rational-ideal checks for the comparison theorem in structure.md.

Run from this directory: python3 -I check_structure.py
"""
from math import gcd, isqrt


def squarefree(n):
    return all(n % (d * d) for d in range(2, isqrt(n) + 1))


def jacobi(a, n):
    """Jacobi symbol, including its zero value and the convention at n = 1."""
    assert n > 0 and n % 2 == 1
    sign = 1
    a %= n
    while a:
        while not a % 2:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def prime_parts(a, p, q):
    i, j = int(a % p == 0), int(a % q == 0)
    return i, j, a // (p**i * q**j)


def check_swap(indices, p, q):
    parts = {a: prime_parts(a, p, q) for a in indices}
    swapped = {a: q**i * p**j * t for a, (i, j, t) in parts.items()}
    pairs = zeros = equal_class = 0
    for a, (i, j, t) in parts.items():
        for b, (ip, jp, s) in parts.items():
            if gcd(a, b) > 1:
                continue
            pairs += 1
            sign = (-1) ** (((t - 1) // 2) * ((s - 1) // 2))
            sign *= (jacobi(t, p) * jacobi(t, q)) ** (ip + jp)
            sign *= (jacobi(s, p) * jacobi(s, q)) ** (i + j)
            left = jacobi(swapped[a], b)
            right = jacobi(swapped[b], a)
            assert left == sign * right, (p, q, a, b)
            if i * jp + j * ip:
                assert left == right == 0
                zeros += 1
            if (i, j, t % 4, jacobi(t, p), jacobi(t, q)) == (
                ip, jp, s % 4, jacobi(s, p), jacobi(s, q)
            ):
                assert a * b == swapped[a] * swapped[b] and a * b % 4 == 1
                equal_class += 1
    print(f"swap {p} and {q}: {pairs} coprime pairs, {zeros} shared zeros, "
          f"{equal_class} equal-class pairs")
    assert zeros and equal_class


def check_primitive_twist(indices):
    entries = forced_zeros = collisions = 0
    for d in (1, 3, 5, 5 * 7, 3 * 7 * 11, 5 * 7 * 11 * 13, 1009 * 5):
        assert squarefree(d)
        D = d // gcd(d, 3)
        for b in indices:
            # S = {2, 3}; the input columns may have a factor at 3.
            bprime = b // gcd(b, 3)
            t = d * bprime // gcd(d, bprime)**2
            for a in indices:
                a0 = gcd(a, 3)
                r = gcd(a // a0, D)
                a1 = a // (a0 * r)
                actual = jacobi(t, a)
                entries += 1
                if bprime % r:
                    assert actual == 0
                    forced_zeros += 1
                    continue
                assert actual == (
                    jacobi(t, a0 * r) * jacobi(d, a1) *
                    jacobi(r, a1) * jacobi(bprime // r, a1)
                ), (a, b, d)
                if actual != jacobi(d, a) * jacobi(bprime, a):
                    collisions += 1
    print(f"primitive twist: {entries} entries, {forced_zeros} forced zeros, "
          f"{collisions} differences from pointwise multiplication")
    assert forced_zeros and collisions


def check_nonlinear_twist():
    def chi(b, a):
        return jacobi(b, a) * jacobi(8, a) ** (b % 8 == 3)
    assert chi(35, 3) == 1
    assert chi(5, 3) * chi(7, 3) == -1
    print("nonmultiplicative column at row 3: 1 against -1")


if __name__ == "__main__":
    indices = [i for i in range(1, 304, 2) if squarefree(i)]
    for q in (13, 89, 193):
        check_swap(indices, 5, q)
    check_primitive_twist(indices)
    check_nonlinear_twist()
