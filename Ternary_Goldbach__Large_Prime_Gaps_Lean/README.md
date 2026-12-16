# Consecutive primes in ternary Goldbach representations

Lean proofs of both parts of [Theorem 1](https://github.com/DottedCalculator/ai-math/blob/a6dc748952a7cb9c9667d4847f56d704976c61da/Ternary_Goldbach__Large_Prime_Gaps.pdf), pp. 1–2.

[GoldbachTheorem1.lean](GoldbachTheorem1.lean) states the theorem using only Mathlib.
[CheckGoldbach.lean](CheckGoldbach.lean) proves that this statement is equivalent to the one in the archive.

## Verification

With [elan](https://github.com/leanprover/elan), Git, Python 3, unzip, tar and xz installed, run

```sh
unzip GoldbachLean-Strings.zip
cd GoldbachLean
bash scripts/verify.sh
lake env lean -R .. -o .lake/build/lib/lean/GoldbachTheorem1.olean ../GoldbachTheorem1.lean
lake env lean -R .. ../CheckGoldbach.lean
```

The final declaration is `GoldbachPaper.checked`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.