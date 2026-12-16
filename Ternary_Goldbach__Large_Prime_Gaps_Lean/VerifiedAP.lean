import Analytic.Progressions
import VerifiedGRH

/-! The progression estimate of §4 for moduli up to X^(1/256). -/

namespace Goldbach

theorem smallModulusPNT : SmallModulusPNT := Analytic.small_modulus dirichletGRH

#print axioms Goldbach.smallModulusPNT

end Goldbach
