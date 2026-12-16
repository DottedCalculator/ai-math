import VerifiedAP
import Analytic.Sharp.Factorial
import Analytic.Power.Factorial
import Analytic.Progression.Theorem

/-! # Three pairs of consecutive primes of equal gap -/
namespace Goldbach

theorem three_pairs : Triple.ThreePairs :=
  Triple.general (Triple.engine smallModulusPNT)

theorem factorial_three_pairs : Triple.FactorialPairs :=
  Triple.factorial (Triple.engine smallModulusPNT)

theorem three_pairs_quantitative : Sharp.General :=
  Sharp.general smallModulusPNT

theorem factorial_three_pairs_quantitative : Sharp.Factorial :=
  Sharp.factorial smallModulusPNT

/-- Corollary 26, with any fixed power of the common gap. -/
theorem factorial_gap_powers : Power.Factorial :=
  Power.factorial smallModulusPNT

theorem three_pairs_under_condition : Progression.Large :=
  Progression.large smallModulusPNT

end Goldbach
