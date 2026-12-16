import Analytic.Weights.Supply
import VerifiedAP
import Analytic.Reduction

/-!
# Consecutive primes in ternary Goldbach representations

Theorem 1, with the progression estimate, the covering construction,
and both divisor profiles instantiated.
-/

namespace Goldbach

theorem of_weight_estimates (w : Fourier.WeightEstimates) : Theorem1i ∧ Theorem1ii :=
  of_sieve_estimates (Fourier.reduce_weights smallModulusPNT w)

theorem of_designs (h : Weights.DesignsExist) : Theorem1i ∧ Theorem1ii :=
  of_weight_estimates (Weights.of_designs h)

/-- Theorem 1 of Alexander Wang's *Consecutive primes in ternary
Goldbach representations*, parts (i) and (ii). -/
theorem theorem1 : Theorem1i ∧ Theorem1ii :=
  of_designs Weights.designs_exist

theorem theorem1_i : Theorem1i := theorem1.1

theorem theorem1_ii : Theorem1ii := theorem1.2

end Goldbach
