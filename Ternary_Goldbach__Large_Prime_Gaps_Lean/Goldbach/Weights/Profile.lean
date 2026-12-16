import Goldbach.Weights.Projection

/-!
# Positive and cancelling one-coordinate weights

The two roles differ in sign and in their first moments. Both use the
same product and projection machinery.
-/
namespace Goldbach.Weights
open Finset Real
noncomputable section

structure Profile (P : Finset ℕ) (k : ℕ) (a : Family) (b R : ℝ) : Prop where
  primes : Primes P
  one : a ∅ = 1
  shrink : Shrinks P a
  surcharge : 0 ≤ b
  radius : 0 < R
  width : ∀ s ⊆ P, a s ≠ 0 → price b s ≤ R/2
  allowance : k * budget P a (price b) ≤ R/8 * mass P a

structure Positive (P : Finset ℕ) (k : ℕ) (a : Family) (R : ℝ) : Prop
    extends Profile P k a 0 R where
  pos : ∀ s ⊆ P, 0 ≤ a s

structure Cancels (P : Finset ℕ) (k : ℕ) (a : Family) (b β R : ℝ) : Prop
    extends Profile P k a b R where
  zero : gain P a = 0
  neg : ∀ s ⊆ P, s ≠ ∅ → a s ≤ 0
  beta : 0 < β
  short : ∀ s ⊆ P, a s ≠ 0 → β * price b s ≤ 1

variable {P I : Finset ℕ} {k : ℕ} {a : Family} {b R β : ℝ}

namespace Profile
variable (H : Profile P k a b R)
include H

lemma norm_ge : 1 ≤ mass P a := mass_one H.primes H.one
lemma norm_pos : 0 < mass P a := zero_lt_one.trans_le H.norm_ge
lemma abs_le (s : Finset ℕ) (hs : s ⊆ P) : |a s| ≤ 1 := by
  simpa [H.one] using H.shrink ∅ s (empty_subset _) hs
lemma price_bound (hi : I.card ≤ k) :
    (I.card:ℝ) * budget P a (price b) ≤ R/8 * mass P a := by
  have hn : 0 ≤ budget P a (price b) :=
    sum_nonneg fun s hs => mul_nonneg (mul_nonneg (sq_nonneg _)
      (voltage_pos (H.primes.sub (mem_powerset.mp hs))).le) (price_nn H.surcharge s)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hn).trans H.allowance

lemma price_large (hi : I.card ≤ k) :
    (I.card:ℝ) * budget P a (price b) ≤ R/4 * mass P a :=
  (H.price_bound hi).trans (mul_le_mul_of_nonneg_right (by linarith [H.radius]) H.norm_pos.le)

lemma lower (hi : I.card ≤ k) :
    mass P a ^ I.card / 2 ≤ energy (I ×ˢ P) variance (coeff I a b R) :=
  total_lower I H.primes H.radius H.surcharge H.norm_pos (H.price_large hi)

lemma down (I : Finset ℕ) : Decreasing (I ×ˢ P) (envelope I a) :=
  envelope_decreases H.shrink I

lemma bounded {A : Flags} (h : A ⊆ I ×ˢ P) : envelope I a A ≤ 1 := by
  unfold envelope prodCoeff
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => H.abs_le _ (pick_subset h _)

end Profile

namespace Positive
variable (H : Positive P k a R)
include H

lemma gain_pos : 0 < gain P a := by
  have he : (∅ : Finset ℕ) ∈ P.powerset := mem_powerset.mpr (empty_subset _)
  exact sum_pos' (fun s hs => mul_nonneg (H.pos _ (mem_powerset.mp hs))
    (voltage_pos (H.primes.sub (mem_powerset.mp hs))).le) ⟨_,he,by simp [H.one,voltage]⟩

lemma boost (hi : I.card ≤ k) :
    mass P a ^ I.card / 2 * gain P a ^ 2 ≤ energy (I ×ˢ P) variance (projected I P a 0 R) :=
  prime_energy I H.primes H.radius H.surcharge H.norm_pos (H.price_large hi) H.width

lemma dom (I : Finset ℕ) :
    Dominates (I ×ˢ P) (fun A => envelope I a A * gain P a) (projected I P a 0 R) := by
  intro A _
  simp only [projected,abs_mul,envelope]
  have h := multiplier_positive H.primes H.pos 0 R (load 0 A)
  rw [abs_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)

lemma down_gain (I : Finset ℕ) :
    Decreasing (I ×ˢ P) (fun A => envelope I a A * gain P a) :=
  fun A B hab hb => mul_le_mul_of_nonneg_right (H.down I A B hab hb) H.gain_pos.le

end Positive

namespace Cancels
variable (H : Cancels P k a b β R)
include H

lemma dom (I : Finset ℕ) : Dominates (I ×ˢ P) (envelope I a) (projected I P a b R) := by
  intro A _
  rw [projected,abs_mul,envelope]
  have h := multiplier_delete H.surcharge H.primes H.zero H.one H.neg R (load b A)
  rw [abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (abs_nonneg _) h.2

lemma tiny (hi : I.card ≤ k) :
    energy (I ×ˢ P) variance (projected I P a b R) ≤
      mass P a ^ I.card * exp (-(β*R/4)) := by
  apply le_trans _ (bad_tail I H.primes H.surcharge H.beta H.norm_pos H.short (H.price_bound hi))
  rw [sum_filter]
  apply sum_le_sum
  intro A hA
  rw [projected_energy]
  have hn := diag_nn H.primes (mem_powerset.mp hA) a
  split
  · have h := multiplier_delete H.surcharge H.primes H.zero H.one H.neg R (load b A)
    apply mul_le_of_le_one_right hn
    exact pow_le_one₀ h.1 h.2
  · next hh =>
    rw [multiplier_full H.width (not_not.mp hh),H.zero]
    simp

end Cancels

lemma energy_mul (U : Flags) (E : Flags → ℝ) (g : ℝ) :
    energy U variance (fun A => E A * g) = energy U variance E * g^2 := by
  rw [energy,energy,sum_mul]
  apply sum_congr rfl
  intro A _
  ring

lemma energy_abs (U : Flags) (E : Flags → ℝ) :
    energy U variance (fun A => |E A|) = energy U variance E := by simp [energy]

end
end Goldbach.Weights
