import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith

/-!
# Dirichlet analytic input, §4

The upstream theorem is for primitive characters. The primes in the
sieve occur in progressions for arbitrary positive moduli. This module
removes the primitive condition and proves the zero-free half-plane
needed for logarithmic derivatives. The optional file VerifiedGRH.lean
supplies the sole premise of these results from the upstream proof.
-/
namespace Goldbach
open DirichletCharacter

def PrimitiveGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

lemma missing_factor_ne_zero {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hnorm : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hnorm
  exact lt_irrefl _ hnorm

theorem PrimitiveGRH.all_characters (grh : PrimitiveGRH) : DirichletGRH := by
  intro q hq χ s hs hs' h
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs1 : s ≠ 1 := by
    intro he
    rw [he,Complex.one_re] at hs'
    exact lt_irrefl _ hs'
  have he := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (.inr hs1)
  rw [changeLevel_primitiveCharacter] at he
  rw [he] at h
  apply grh _ _ χ.primitiveCharacter_isPrimitive s hs hs'
  exact (mul_eq_zero.mp h).resolve_right (Finset.prod_ne_zero_iff.mpr fun _ hp =>
    missing_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs)

theorem DirichletGRH.nonzero (grh : DirichletGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (h : 1/2 < s.re)
    (hpole : χ ≠ 1 ∨ s ≠ 1) : χ.LFunction s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h₁ | h₁
  · intro hz
    exact (ne_of_gt h) (grh q χ s (by linarith) h₁ hz)
  exact χ.LFunction_ne_zero_of_one_le_re hpole h₁

end Goldbach
