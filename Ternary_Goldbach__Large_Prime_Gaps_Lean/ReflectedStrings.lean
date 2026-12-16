import SharedPairs
import Analytic.Strings.Theorem

/-! # Arbitrarily long reflected strings and prescribed divisors -/
namespace Goldbach

/-- The reflected-string assertion in the abstract. The two rows
have n+1 terms, where n may be any fixed positive integer. -/
theorem reflected_strings : Strings.StringTheorem :=
  Strings.strings smallModulusPNT

end Goldbach
