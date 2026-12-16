import Applications
import Analytic.Shared.Advance

/-! # Sharing the first pair in advance -/
namespace Goldbach

theorem first_pair_distributions : Shared.Pools :=
  Shared.pool_families smallModulusPNT

/-- A near-linear number of common first pairs for any set of up to
X^(1/65536) targets. The family of lengths is chosen before that set. -/
theorem shared_first_pairs : Shared.Simultaneous :=
  Shared.simultaneous first_pair_distributions

/-- One family of lengths works for simultaneous targets and preselected lists. -/
theorem advance_pairs : Shared.SharedFamilies :=
  Shared.advance_and_shared first_pair_distributions

end Goldbach
