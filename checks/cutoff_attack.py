"""Look for exceptions near the odd-order cutoff, using integer intervals.

This test compares just the two candidates, including the case n=5,k=4
where a separate graph beats both. It uses no graph enumeration, Lean
results or graph-counting code from check_runner_up.py. Python 3.10+.
"""
from math import comb, isqrt

# At n=10^20 + 1 and k=8 the relative gap is approximately 10^(-42).
SCALE = 10**60


def squared(d, selected):
    return selected * d * d


def weight(z, k):
    return isqrt(z * SCALE**2 // k)


def scores(n, k):
    """Truncated totals, each within binom(n,k) integer units."""
    m = n // 2

    # For A, avoid the disconnected terms by requiring both classes.
    move = 0
    for i in range(1, k):
        j = k - i
        count = comb(m-1, i) * comb(m+2, j)
        z = squared(m+2, i) + squared(m-1, j)
        move += count * weight(z, k)

    # For E, fix whether each endpoint of the removed edge is selected,
    # then choose the remaining vertices from the two ordinary pools.
    erase = 0
    for x, y in ((0, 0), (0, 1), (1, 0), (1, 1)):
        ordinary = k-x-y
        for i in range(ordinary+1):
            j = ordinary-i
            if (i+x == 0 or j+y == 0) or (x and y and (i == 0 or j == 0)):
                continue
            count = comb(m-1, i) * comb(m, j)
            z = squared(m+1, i) + squared(m, j+x) + squared(m-1, y)
            erase += count * weight(z, k)
    return move, erase


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    orders = list(range(5, 4000, 2)) + [10**p + 1 for p in (5, 8, 12, 16, 20)]
    cases = 0
    for k in range(2, 9):
        # The normalized margin is n*k*abs(f(E) - f(A)). Keep its
        # lower bound as an unreduced fraction until printing it.
        min_n, num, den = None, 1, 1
        for n in orders:
            if k > n:
                continue
            move, erase = scores(n, k)
            N = comb(n, k)
            expect_move = k <= 4 or (k == 5 and n >= 11) or (
                k == 6 and n >= 21) or (k == 7 and n >= 53)
            gap = (move - erase if expect_move else erase - move) - N
            if gap <= 0:
                raise ArithmeticError(f"Undecided order or counterexample at n={n}, k={k}")
            if k == 8 and 8*n*k*gap <= SCALE*N:
                raise ArithmeticError(f"Normalized margin may be below 1/8 at n={n}")
            if min_n is None or n*k*gap*den < num*SCALE*N:
                min_n, num, den = n, n*k*gap, SCALE*N
            cases += 1
        # Integer division down to 12 decimal places.
        scaled = num * 10**12 // den
        print(f"k={k}, smallest lower bound at n={min_n}, "
              f"margin > {scaled//10**12}.{scaled%10**12:012d}")
    print(f"PASS. Verified strict separation for {cases:,} odd-order candidate pairs.")


if __name__ == "__main__":
    main()
