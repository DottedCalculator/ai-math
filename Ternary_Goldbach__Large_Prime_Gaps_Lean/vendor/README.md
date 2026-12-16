# Source dependencies

`sources.tar.xz` contains Lean source files only. The verification script
extracts them to `.lake/upstream`. The project pins Mathlib separately
in [lake-manifest.json](../lake-manifest.json).

* The 1,221 modules under `OAI/` come from
  [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean).
  These include the proof used by [VerifiedGRH.lean](../VerifiedGRH.lean).
  See [LICENSE-openai-math](LICENSE-openai-math).
* [LongGapsBetweenPrimes.lean](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean)
  supplies estimates for the preliminary sieve. The port to Mathlib 4.34.1
  uses the nonnegative versions of `Finset.prod_le_prod` and
  `Finset.prod_le_one`. Lean may print deprecation warnings from this file.
  See [LICENSE-openai-long-gaps](LICENSE-openai-long-gaps).
