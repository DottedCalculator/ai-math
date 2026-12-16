# Source dependencies

`sources.tar.xz` contains only Lean source. No compiled proof objects
are distributed. The SHA-256 digest is recorded in SHA256SUMS.

* 1221 unmodified modules in OAI/ from
  [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean),
  Apache 2.0, see LICENSE-openai-math. These are the import closure of
  the solution to the extended Riemann hypothesis and the analytic and
  sieve tools listed in scripts/install_upstream.py. That script checks
  the combined hash of the paths and contents before staging any files.
* [LongGapsBetweenPrimes.lean](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean)
  from OpenAI, Apache 2.0, see LICENSE-openai-long-gaps. The port to
  Mathlib 4.34.1 replaces Finset.prod_le_prod and Finset.prod_le_one
  by the corresponding nonnegative lemmas with a subscript zero.
  The imported proof can emit deprecation warnings.

To independently reproduce the staged sources, from the project root
run `python3 scripts/install_upstream.py /path/to/pinned-openai-math/lean`
and `python3 scripts/install_lg.py`. The latter downloads and hashes the
pinned original and applies the port. Compare .lake/upstream to the
extracted archive. The bundled sources allow the normal verification
script to skip downloading the full upstream repositories.
