"""Cross-check all finite Lean score bounds by direct integer summation.

Run with Python 3.10+ after building the project.

lake env lean --run checks/Intervals.lean | python3 -B checks/intervals.py

This test supplies supplementary
evidence. The proof of the finite inequalities lives in Lean.
"""
from math import comb
import sys

import check_runner_up as direct


def main():
    records = sys.stdin.read().splitlines()
    direct.SCALE = 10**80
    choose = [[comb(n, i) for i in range(n + 1)] for n in range(120)]
    rows = 0
    for n in range(4, 120):
        candidates = direct.candidates(n, choose)
        for k in range(2, n + 1):
            fields = records[rows].split()
            if len(fields) != 10 or fields[-1] != "true" or fields[:2] != [str(n), str(k)]:
                raise ValueError(f"Unexpected result at n={n}, k={k}: {fields}")
            digits = int(fields[2])
            if digits <= 0:
                raise ValueError("Invalid scale")
            for j, scores in enumerate(candidates):
                low, high = map(int, fields[3+2*j:5+2*j])
                # Direct scores enclose the sum of RMS values, while the
                # Lean bounds enclose n times that sum at their own scale.
                left = scores[k] * n * digits
                right = (scores[k] + choose[n][k]) * n * digits
                if not low * direct.SCALE <= left <= right <= high * direct.SCALE:
                    raise ValueError(f"Interval discrepancy at n={n}, k={k}, candidate {j}")
            rows += 1
    if len(records) != rows:
        raise ValueError(f"Unexpected additional output: {records[rows:]}")
    print(f"PASS. Direct integer intervals lie inside all {3*rows:,} Lean score bounds for {rows:,} cases.")


if __name__ == "__main__":
    main()
