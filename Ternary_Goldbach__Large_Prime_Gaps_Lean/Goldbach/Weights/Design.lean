import Goldbach.Weights.Environment

/-!
# One sieve design for both rows and the third summand

The positive coordinates detect primes, the negative coordinates detect
the presence of a small factor. The third summand uses no positive
coordinates and subtracts all single-coordinate miss weights.
-/

namespace Goldbach.Weights
open Finset Real
noncomputable section

structure Design where
  P : Finset ℕ
  B : Finset ℕ
  k : ℕ
  h : ℕ
  x : ℝ
  R : ℝ
  b : ℝ
  β : ℝ
  a : Family
  d : Family
  env : LocalScale P B k x
  few : (h:ℝ) ≤ x
  good : Positive P k a R
  bad : Cancels B h d b β R
  tail : exp (-(β*R/4)) ≤ 1/x^20

namespace Design
variable (D : Design)

def FlagsAt (I J : Finset ℕ) := (I ×ˢ D.P) ∪ (J ×ˢ D.B)

def normal (I J : Finset ℕ) := mass D.P D.a ^ I.card * mass D.B D.d ^ J.card

def main (I J : Finset ℕ) :=
  join (I ×ˢ D.P) (J ×ˢ D.B) (coeff I D.a 0 D.R) (coeff J D.d D.b D.R)

def majorant (I J : Finset ℕ) :=
  join (I ×ˢ D.P) (J ×ˢ D.B) (envelope I D.a) (envelope J D.d)

/-- I already omits the tested positive label. -/
def atPrime (I J : Finset ℕ) :=
  join (I ×ˢ D.P) (J ×ˢ D.B) (projected I D.P D.a 0 D.R) (coeff J D.d D.b D.R)

def primeEnvelope (I J : Finset ℕ) :=
  join (I ×ˢ D.P) (J ×ˢ D.B) (fun A => envelope I D.a A * gain D.P D.a)
    (envelope J D.d)

/-- J already omits the missed negative label. -/
def atMiss (I J : Finset ℕ) :=
  join (I ×ˢ D.P) (J ×ˢ D.B) (coeff I D.a 0 D.R) (projected J D.B D.d D.b D.R)

def missEnvelope (I J : Finset ℕ) :=
  join (I ×ˢ D.P) (J ×ˢ D.B) (envelope I D.a)
    (fun A => |projected J D.B D.d D.b D.R A|)

def weight (I J : Finset ℕ) (r : Flag → ℕ) :=
  squareWeight (D.FlagsAt I J) r (D.main I J)

def missed (I J : Finset ℕ) (r : Flag → ℕ) (i : ℕ) :=
  squareWeight (D.FlagsAt I (J.erase i)) r (D.atMiss I (J.erase i))

def detect (I J : Finset ℕ) (r : Flag → ℕ) (i : ℕ) :=
  squareWeight (D.FlagsAt (I.erase i) J) r (D.atPrime (I.erase i) J)

lemma weight_nn (I J : Finset ℕ) (r : Flag → ℕ) (t : ℕ) : 0 ≤ D.weight I J r t := sq_nonneg _
lemma missed_nn (I J : Finset ℕ) (r : Flag → ℕ) (i t : ℕ) : 0 ≤ D.missed I J r i t := sq_nonneg _

lemma normal_ge (I J : Finset ℕ) : 1 ≤ D.normal I J :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ D.good.norm_ge) (one_le_pow₀ D.bad.norm_ge)

lemma normal_pos (I J : Finset ℕ) : 0 < D.normal I J := zero_lt_one.trans_le (D.normal_ge I J)

variable {I J : Finset ℕ} {i t : ℕ} {r : Flag → ℕ}

lemma normal_erase (I J : Finset ℕ) (i : ℕ) :
    D.normal I (J.erase i) ≤ D.normal I J := by
  unfold normal
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.bad.norm_ge (card_le_card (erase_subset ..)))
    (pow_nonneg D.good.norm_pos.le _)

lemma normal_factor (hu : i ∈ I) (J : Finset ℕ) :
    D.normal I J = D.normal (I.erase i) J * mass D.P D.a := by
  have he := card_erase_add_one hu
  unfold normal
  rw [←he,pow_succ]; ring

lemma fits (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) : Fits D.P D.B D.k D.x (D.FlagsAt I J) :=
  fit_pair _ D.env.sub hi ((Nat.cast_le.mpr hj).trans D.few)

lemma subset {I' J' : Finset ℕ} (hi : I' ⊆ I) (hj : J' ⊆ J) :
    D.FlagsAt I' J' ⊆ D.FlagsAt I J :=
  union_subset_union (product_subset_product hi (Subset.refl _)) (product_subset_product hj (Subset.refl _))

lemma at_miss (hd : Disjoint I J) (hi : i ∈ J) (hm : Miss D.B r i t) :
    D.weight I J r t = D.missed I J r i t := by
  unfold weight main missed atMiss FlagsAt
  rw [square_join (grid_sep hd _),square_join (grid_sep (hd.mono_right (erase_subset ..)) _),
    projected_miss hm hi]

lemma at_prime (hd : Disjoint I J) (hi : i ∈ I) (hm : Miss D.P r i t) :
    D.weight I J r t = D.detect I J r i t := by
  unfold weight main detect atPrime FlagsAt
  rw [square_join (grid_sep hd _),square_join (grid_sep (hd.mono_left (erase_subset ..)) _),
    projected_miss hm hi]

lemma main_bounds (hd : Disjoint I J) :
    Bounds (D.FlagsAt I J) (D.main I J) (D.majorant I J) (D.normal I J) :=
  (D.good.bounds I).join (D.bad.bounds J) (grid_sep hd D.P)

lemma main_lower (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) :
    D.normal I J / 4 ≤ energy (D.FlagsAt I J) variance (D.main I J) := by
  unfold normal main FlagsAt
  rw [energy_join (grid_sep hd _)]
  have hl := D.good.lower hi
  have hr := D.bad.lower hj
  have hl0 : 0 ≤ mass D.P D.a ^ I.card / 2 := by have := D.good.norm_pos; positivity
  have hr0 : 0 ≤ mass D.B D.d ^ J.card / 2 := by have := D.bad.norm_pos; positivity
  linarith only [mul_le_mul hl hr hr0 (hl0.trans hl)]

lemma prime_bounds (hd : Disjoint I J) :
    Bounds (D.FlagsAt I J) (D.atPrime I J) (D.primeEnvelope I J)
      (D.normal I J * gain D.P D.a ^ 2) := by
  have hh := (D.good.bounds_proj I).join (D.bad.bounds J) (grid_sep hd D.P)
  unfold normal
  rw [mul_right_comm]
  exact hh

lemma prime_lower (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) :
    (D.normal I J * gain D.P D.a ^ 2) / 4 ≤ energy (D.FlagsAt I J) variance (D.atPrime I J) := by
  unfold normal atPrime FlagsAt
  rw [energy_join (grid_sep hd _)]
  have hl := D.good.boost hi
  have hr := D.bad.lower hj
  have hl0 : 0 ≤ mass D.P D.a ^ I.card / 2 * gain D.P D.a ^ 2 := by have := D.good.norm_pos; positivity
  have hr0 : 0 ≤ mass D.B D.d ^ J.card / 2 := by have := D.bad.norm_pos; positivity
  linarith only [mul_le_mul hl hr hr0 (hl0.trans hl)]

lemma miss_bounds (hd : Disjoint I J) :
    Bounds (D.FlagsAt I J) (D.atMiss I J) (D.majorant I J) (D.normal I J) :=
  (D.good.bounds I).join (D.bad.bounds_proj J) (grid_sep hd D.P)

lemma miss_better (I J : Finset ℕ) :
    Dominates (D.FlagsAt I J) (D.missEnvelope I J) (D.atMiss I J) ∧
    DecreasesIn (D.FlagsAt I J) (D.missEnvelope I J) (D.P \ D.B) := by
  have hh : Dominates (J ×ˢ D.B) (fun A => |projected J D.B D.d D.b D.R A|)
      (projected J D.B D.d D.b D.R) := fun _ _ => le_rfl
  exact ⟨(D.good.bounds I).dom.join hh, joint_dec (D.good.bounds I).dom hh
    (D.good.down I) (independent_decreasing _ _ (fun _ hp => (mem_sdiff.mp hp).2) _ _)⟩

lemma miss_small (hd : Disjoint I J) (hj : J.card ≤ D.h) :
    energy (D.FlagsAt I J) variance (D.missEnvelope I J) ≤ D.normal I J * (1/D.x^20) := by
  unfold FlagsAt missEnvelope normal
  rw [energy_join (grid_sep hd _),energy_envelope,energy_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((D.bad.tiny hj).trans
      (mul_le_mul_of_nonneg_left D.tail (pow_nonneg D.bad.norm_pos.le _)))
    (pow_nonneg D.good.norm_pos.le _)

lemma main_short (I J : Finset ℕ) :
    short (D.FlagsAt I J) (D.main I J) (D.R + D.R) :=
  (D.good.toProfile.short I).join (D.bad.toProfile.short J)

lemma miss_short (I J : Finset ℕ) :
    short (D.FlagsAt I J) (D.atMiss I J) (D.R + D.R) :=
  (D.good.toProfile.short I).join (D.bad.short_proj J)

end Design
end
end Goldbach.Weights
