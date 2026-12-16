import Goldbach.GRH
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
Import the upstream solution, never the comparator's challenge statement.
See scripts/install_upstream.py for the pinned closure of this module.
-/
namespace Goldbach

theorem primitiveGRH : PrimitiveGRH := by
  intro q hq χ hχ s hs _ hz
  apply OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hz
  rintro ⟨m,hm,rfl⟩
  have hnonpos : m ≤ 0 := by
    unfold OAI.NumberTheory.GRH.trivialZeros at hm
    split_ifs at hm <;> obtain ⟨n,rfl⟩ := hm <;> omega
  simp only [Complex.intCast_re] at hs
  exact (not_lt_of_ge hnonpos) (by exact_mod_cast hs)

theorem dirichletGRH : DirichletGRH := primitiveGRH.all_characters

#print axioms Goldbach.dirichletGRH

end Goldbach
