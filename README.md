# Counting weakly Γ-free matrices by reversing the column automaton

**Ziyun Jing** · Independent Researcher

[Version 1.0.0](https://github.com/coldbean-s/gamma-free-matrices/releases/tag/v1.0.0) · 23 December 2026 · Preprint · [DOI 10.5281/zenodo.25561147](https://doi.org/10.5281/zenodo.25561147) · [Citation](CITATION.cff)

[Research note (PDF)](paper/GammaFree.pdf) · [TeX source](paper/GammaFree.tex) · [Verification transcript](verification.log) · [Project statement](#project-statement) · [Licenses](LICENSING.md)

This preprint concerns Problem 6 of §19 of Donald Knuth's [Parades and Poly-Bernoulli Bijections](https://www-cs-faculty.stanford.edu/~knuth/papers/poly-Bernoulli.pdf). It also answers the parity question at the end of [Ho Boon Suan's MathOverflow post](https://mathoverflow.net/q/468136). Kitaev, Mansour and Vella gave an [earlier automaton for fixed-height pattern avoidance](https://cs.uwaterloo.ca/journals/JIS/VOL8/Mansour/jiskmv3.pdf). [Daniel Weber](https://mathoverflow.net/a/468150) gave a parent-pointer formulation and proved the polynomial form. No priority or optimality claim is made.

Let $G_{m,n}$ count binary matrices with no ordered two-row, two-column submatrix whose first row is $(1,1)$ and whose second row is $(1,0)$. The two rows and two columns may be nonconsecutive. An all-ones square is allowed.

* For positive dimensions $G_{m,n}$ is odd precisely when both dimensions are even. An empty dimension gives one matrix.
* Let $q_{m,k}$ count accepted words of length $k$ in which every letter changes the state. It is positive exactly for $0\le k\le \binom{m}{2}$ and even for $k\ge2$.
* A backward recurrence computes the strict counts on unlabelled rooted trees, with multiplicity obtained by growing one leaf at a time. See equations (3)–(5) in the note. The time and space bound for precomputing these integers is $T_{m+1}\,\mathrm{poly}(m)$, where $T_s$ counts rooted tree shapes. Final evaluation also depends on the long dimension and the output size.

$$
G_{m,n}=\sum_{k=0}^{\min(n,\binom{m}{2})}\binom{n}{k}(m+1)^{n-k}q_{m,k}.
$$

## Reproduce

Lean 4.19.0 and its bundled Std library suffice for the proofs. No Mathlib or third-party Lean packages are needed. Run these commands from the root, with the pinned Lean toolchain available.

```sh
bash scripts/check.sh
```

For a full check including independent numerical tests, use Python 3.8+, GNU C++17 and GMP with its C++ bindings.

```sh
bash scripts/check.sh --with-cpp
```

The script invokes Lake, displays theorem statements and axiom dependencies using [Audit.lean](Audit.lean), and runs [Replay.lean](Replay.lean). The latter uses Lean's own kernel to replay the project's logical declarations against a fresh Init and Std environment. It rejects new logical axioms, direct sorry dependencies and transitive axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Lean-generated unsafe or partial runtime helpers are excluded from replay. The transcript includes compiler-generated declarations in its counts.

[tests/crosscheck.py](tests/crosscheck.py) enumerates every bit matrix for small dimensions and independently computes labelled forward tables up to height seven. It compiles four C++ variants into a temporary directory and compares totals and coefficients, including for dimensions crossing the modulus. To rebuild the note, run `xelatex GammaFree.tex` twice from `paper/`.

## Read the formalization

The most useful entry point is [count_by_growth](GammaFree/Growth.lean). It derives a matrix count from the incremental shape weights and the reverse recurrence. The result is unconditional for a representative picked by classical choice. The more general theorem `coefficients` accepts a normalizer that returns a renaming of its input. Correctness is independent of how aggressively isomorphic copies are merged.

| File | Selected results |
| --- | --- |
| [Parity](GammaFree/Parity.lean) | Explicit pattern, duplicate-free complete enumeration, involution, rectangular and diagonal parity |
| [Reverse](GammaFree/Reverse.lean) | Acceptance equivalence, inverse transition, incoming multiplicities, renaming |
| [Transfer](GammaFree/Transfer.lean) | Binomial transform for constant-loop automata and triangular uniqueness |
| [Concrete](GammaFree/Concrete.lean) | Matching the automaton to the matrix definition, loop count and coefficient parity |
| [Rank](GammaFree/Rank.lean) | Exact support of the strict coefficients and truncated sum |
| [Compression](GammaFree/Compression.lean) | Labelled enumeration, marked sums and grouping by isomorphism |
| [Strict](GammaFree/Strict.lean) | Reverse strict recurrence, marked renaming, equality with forward coefficients |
| [Growth](GammaFree/Growth.lean) | Incremental shape weights and final count |

The mathematical argument for the running time, efficient bracket encoding, memoization, optional pruning, GMP and modular arithmetic, and the C++ implementation itself are outside the Lean proof. No statement about the original parent-jump history count or its top two coefficients is part of this project.

## Run the solver

```sh
g++ -std=c++17 -O3 examples/GammaFree.cpp -lgmpxx -lgmp -o gf
echo 5 5 | ./gf
# 1725320

g++ -std=c++17 -O3 -DMOD998 examples/GammaFree.cpp -o gm
echo 8 9 | ./gm
# 399228307
```

The solver accepts two nonnegative integers in signed 64-bit range. It transposes first to use the shorter side as the height, which must be at most 15. Very long exact outputs can exceed available memory. Passing `-DCOEFFICIENTS` disables transposition and prints each index and strict count before the total. The first dimension is then the height. The modular build uses 998244353.

## Project statement

Ziyun Jing posed the original problem of counting sequences of parent-pointer jumps, set the computational goals, and directed the search for connections to open problems in combinatorics. Jing also requested a formal verification of the matrix counting results in Lean.

**Competitive programming background.** In the 2025 season, Jing won silver at an ICPC Asia Regional Contest, qualified for the ICPC Asia East Continent Final (EC-Final), and won silver at the China Collegiate Programming Contest (CCPC) Final.

**AI assistance and review.** OpenAI ChatGPT and Codex were used extensively for mathematical exploration, proof discovery, Lean formalization, implementation, testing, drafting and reference checking. The preprint has not been peer reviewed. Independent human verification is pending.

## Citation

Jing, Ziyun (2026). *Counting weakly Γ-free matrices by reversing the column automaton* (Version 1.0.0). Zenodo. [https://doi.org/10.5281/zenodo.25561147](https://doi.org/10.5281/zenodo.25561147)

## Licensing

The paper is licensed under [CC BY 4.0](paper/LICENSE). The software and project documentation are licensed under [Apache-2.0](LICENSE). See [license scope](LICENSING.md).
