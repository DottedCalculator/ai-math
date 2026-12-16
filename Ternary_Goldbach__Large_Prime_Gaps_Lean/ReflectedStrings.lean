import SharedPairs
import Analytic.Strings.Theorem

namespace Goldbach

/-- Here n counts gaps, so each string contains n+1 primes. -/
theorem reflected_strings : Strings.StringTheorem :=
  Strings.strings smallModulusPNT

end Goldbach
