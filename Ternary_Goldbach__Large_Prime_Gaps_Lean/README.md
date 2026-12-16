# Consecutive primes in ternary Goldbach representations

Lean proofs for [https://github.com/DottedCalculator/ai-math/blob/093760d2e0ebbd2ab6e638757656f6dbbf677c94/Ternary_Goldbach__Large_Prime_Gaps.pdf](https://github.com/DottedCalculator/ai-math/blob/093760d2e0ebbd2ab6e638757656f6dbbf677c94/Ternary_Goldbach__Large_Prime_Gaps.pdf).

[GoldbachTheorem1.lean](GoldbachTheorem1.lean) states both parts of Theorem 1.
[ThreePairStatement.lean](ThreePairStatement.lean) states the three-pair results.
Both files import only Mathlib.

## Three equal gaps

For every sufficiently large odd $N$ there are three pairs of consecutive primes
$(p,p+g)$, $(q,q+g)$ and $(r,r+g)$ with

$$N=p+q+r+g,\qquad g\mid p-1.$$

The six primes are distinct. For the single target in (12.1) we obtain
$\gg H_0(N)$ lengths $g\asymp H_0(N)$, where $H_0(N)=\log N\log_2 N$.

Theorem 22 gives the larger scale $H$ when $N$ satisfies (1.7). Here

$$H(N)=\frac{\log N\,(\log_2 N)^2\log_4 N}{(\log_3 N)^2}.$$

For $N=n!+3$, Corollary 26 gives $\gg H(N)$ lengths $g\asymp H(N)$.
For any fixed integer $b\ge1$ we can require $g^b$ to divide $n!$, $p-1$,
$q+g-1$ and $r-1$. In particular all six primes are $1\pmod g$.

For any fixed $\nu\ge0$ and each selected length there are at least

$$M=N\exp\!\left(-\frac{\log N}{(\log_2 N)^\nu}\exp(-\sqrt{\log_3 N})\right)$$

choices of $p$, each with at least $M$ distinct completions $(q,r)$.
Here $\log_j$ is the $j$-fold iterated natural logarithm.

## Verification

From this directory, with [elan](https://github.com/leanprover/elan), Git, Python 3, tar and xz installed, run

```sh
bash scripts/verify.sh
```

[CheckGoldbach.lean](CheckGoldbach.lean) and [CheckThreePairs.lean](CheckThreePairs.lean)
prove equivalence with the separate statements. The main declarations are

| Result | Declaration |
| --- | --- |
| Theorem 1 | `GoldbachPaper.checked` |
| Theorem 22, equation (12.1) | `GoldbachPaper.Three.quantitative` |
| Theorem 22 under (1.7) | `GoldbachPaper.Three.under_condition` |
| Corollary 26 | `GoldbachPaper.Three.factorial_gap_powers` |

The script checks the axioms listed in [Audit.lean](Audit.lean).
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
The project uses Lean 4.34.1 and includes the [source dependencies](vendor/README.md)
for the proof of Dirichlet GRH.

For a fresh kernel replay of the three-pair proofs and their imports, run

```sh
lake env leanchecker --fresh CheckThreePairs
```
