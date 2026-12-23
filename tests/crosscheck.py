#!/usr/bin/env python3
"""Cross-check examples/GammaFree.cpp. Run with Python 3.8+, g++, and GMP.

No external data or Python packages are required. All binaries are temporary.
"""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parents[1] / "examples" / "GammaFree.cpp"
MOD = 998244353


def check(actual, expected, case):
    if actual != expected:
        raise AssertionError(f"{case}: got {actual!r}, expected {expected!r}")


def brute(m, n):
    """Test every bit matrix against all ordered 2-by-2 submatrices."""
    patterns = []
    for i, j in combinations(range(m), 2):
        for a, b in combinations(range(n), 2):
            ones = (1 << (i * n + a)) | (1 << (i * n + b)) | (1 << (j * n + a))
            patterns.append((ones | (1 << (j * n + b)), ones))
    return sum(all(x & mask != ones for mask, ones in patterns)
               for x in range(1 << (m * n)))


def forward(m):
    """Enumerate labelled successor states. The sentinel m means no parent."""
    columns = [tuple(i for i in range(m) if mask & (1 << i))
               for mask in range(1 << m)]
    start = (m,) * m
    edges = {}

    def successors(state):
        if state not in edges:
            targets = []
            loops = 0
            for col in columns:
                if any(state[i] != m and state[i] not in col for i in col):
                    continue
                new = list(state)
                for i, j in zip(col, col[1:]):
                    new[i] = j
                dest = tuple(new)
                if dest == state:
                    loops += 1
                else:
                    targets.append(dest)  # Keep parallel transitions.
            check(loops, m + 1, ("loops", state))
            edges[state] = targets
        return edges[state]

    counts = Counter({start: 1})
    q = []
    for _ in range(comb(m, 2) + 1):
        q.append(sum(counts.values()))
        following = Counter()
        for state, ways in counts.items():
            for dest in successors(state):
                following[dest] += ways
        counts = following
    check(len(counts), 0, ("degree upper bound", m))
    check(all(q), True, ("coefficient support", m))
    check([x % 2 for x in q[2:]], [0] * len(q[2:]), ("even tail", m))
    return q


def total(q, m, n, modulus=None):
    """The binomial transform, without modular divisions."""
    acc = 0
    for k, value in enumerate(q):
        if k > n:
            break
        power = (m + 1) ** (n - k) if modulus is None else pow(m + 1, n - k, modulus)
        acc += comb(n, k) * value * power
    return acc if modulus is None else acc % modulus


def compile_solver(directory, modular, coefficients):
    exe = directory / f"gf-{int(modular)}-{int(coefficients)}"
    args = ["g++", "-std=c++17", "-O2"]
    if modular:
        args.append("-DMOD998")
    if coefficients:
        args.append("-DCOEFFICIENTS")
    args += [str(SOURCE), "-o", str(exe)]
    if not modular:
        args += ["-lgmpxx", "-lgmp"]
    run(args, check=True)
    return exe


def test_case(exe, modular, coefficients, m, n, q, transpose=False):
    rows_in, cols_in = (n, m) if transpose else (m, n)
    reply = run([str(exe)], input=f"{rows_in} {cols_in}\n", text=True, capture_output=True,
                check=True, timeout=20)
    modulus = MOD if modular else None
    expected = []
    if coefficients:
        expected += [[k, value % MOD if modular else value] for k, value in enumerate(q)]
    expected.append([total(q, m, n, modulus)])
    rows = [list(map(int, line.split())) for line in reply.stdout.splitlines()]
    check(rows, expected, (exe.name, rows_in, cols_in))


def main():
    coeff = [forward(m) for m in range(8)]
    small = [(m, n) for m in range(7) for n in range(7) if m * n <= 16]
    for m, n in small:
        check(total(coeff[m], m, n), brute(m, n), ("brute", m, n))
    print(f"Passed {len(small)} brute-force shapes, including empty dimensions.")
    print("Labelled forward counts checked for 0 <= m <= 7.")

    cases = set(small)
    cases.update((m, n) for m in range(8) for n in (0, 1, 7, 22, 103))
    tested = 0
    with TemporaryDirectory(prefix="gamma-free-") as tmp:
        for modular in (False, True):
            for coefficients in (False, True):
                exe = compile_solver(Path(tmp), modular, coefficients)
                for m, n in sorted(cases):
                    test_case(exe, modular, coefficients, m, n, coeff[m])
                    tested += 1
                if not coefficients:
                    # Default mode must transpose before checking its row limit.
                    for m, n in ((0, 20), (1, 23), (6, 37)):
                        for transpose in (False, True):
                            test_case(exe, modular, False, m, n, coeff[m], transpose)
                            tested += 1
                if modular:
                    # These lengths exercise reduction across the characteristic.
                    for n in (MOD - 1, MOD, MOD + 1, 2 * MOD + 5, 10**12 + 39, 2**63 - 1):
                        test_case(exe, True, coefficients, 7, n, coeff[7])
                        tested += 1
    print(f"Passed {tested} C++ runs across exact, MOD998, and both COEFFICIENTS builds.")


if __name__ == "__main__":
    main()
