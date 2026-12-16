import Analytic.Progressions
import VerifiedGRH

/-!
The quantitative progression theorem for §4. This includes a complete
proof of its GRH input. No hypothesis on Dirichlet characters is passed
to the final declaration.
-/
namespace Goldbach

theorem smallModulusPNT : SmallModulusPNT := Analytic.small_modulus dirichletGRH

#print axioms Goldbach.smallModulusPNT

end Goldbach
