import Goldbach.Weights.Layers

/-!
# Normalization and cancellation

The positive profile divides the whole ladder by its value at 1. The
negative profile gives 1 coefficient 1 and redistributes mass −1 over
all nonempty subsets, with the same ladder as the relative weight.
-/
namespace Goldbach.Weights
open Real Finset
noncomputable section

def boost (T : ℝ) (J : ℕ) : Family := fun s => ladder T J s / ladder T J ∅
def amount (P : Finset ℕ) (T : ℝ) (J : ℕ) := gain P (ladder T J) - ladder T J ∅
def cancel (P : Finset ℕ) (T : ℝ) (J : ℕ) : Family :=
  fun s => if s = ∅ then 1 else -(ladder T J s / amount P T J)

variable {P s : Finset ℕ} {b L c C T R β x : ℝ} {J k : ℕ}

lemma mass_div (a : Family) (u : ℝ) (P : Finset ℕ) :
    mass P (fun s => a s/u) = mass P a / u^2 := by
  unfold mass
  simp only [mul_pow,inv_pow,div_eq_mul_inv,sum_mul,mul_right_comm]

lemma gain_div (a : Family) (u : ℝ) (P : Finset ℕ) :
    gain P (fun s => a s/u) = gain P a / u := by
  unfold gain
  simp only [div_eq_mul_inv,sum_mul,mul_right_comm]

lemma budget_div (a f : Family) (u : ℝ) (P : Finset ℕ) :
    budget P (fun s => a s/u) f = budget P a f / u^2 := by
  unfold budget
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro s _
  ring

lemma cancel_zero (h : 0 < amount P T J) : gain P (cancel P T J) = 0 := by
  have ha : ∅ ∈ P.powerset := mem_powerset.mpr (empty_subset _)
  have hm : ∑ s ∈ P.powerset.erase ∅, ladder T J s * voltage s = amount P T J := by
    rw [amount,gain,←sum_erase_add _ _ ha]
    simp [voltage]
  rw [gain,← sum_erase_add _ _ ha]
  have he : ∑ s ∈ P.powerset.erase ∅, cancel P T J s * voltage s =
      -(∑ s ∈ P.powerset.erase ∅, ladder T J s * voltage s) / amount P T J := by
    simp only [div_eq_mul_inv,neg_mul,←sum_neg_distrib,sum_mul]
    apply sum_congr rfl
    intro s hs
    rw [cancel,ite_eq_right (mem_erase.mp hs).1]
    ring
  rw [he,hm,neg_div,div_self h.ne']
  simp [cancel,voltage]

lemma cancel_budget (P : Finset ℕ) (T : ℝ) (J : ℕ) (b : ℝ) :
    budget P (cancel P T J) (price b) = budget P (ladder T J) (price b) / amount P T J ^ 2 := by
  rw [← budget_div]
  apply sum_congr rfl
  intro s _
  by_cases h : s = ∅
  · subst s; simp [price,cost]
  rw [cancel,ite_eq_right h,neg_sq]

namespace LayerBounds
variable (H : LayerBounds P b L c C T J)
include H

lemma at_zero : 0 < ladder T J ∅ :=
  zero_lt_one.trans_le (ladder_ge H.steps (by simpa [cost] using H.start.le))

lemma ladder_pos : 0 < mass P (ladder T J) :=
  (div_pos (mul_pos H.low H.start) H.logpos).trans_le H.ladder_mass_lower

omit H in
lemma good {P : Finset ℕ} {L c C T : ℝ} {J : ℕ}
    (H : LayerBounds P 0 L c C T J) (hr : 0 < R)
    (hw : 2^J * T ≤ R/2) (hk : 32 * k * J * C * T ≤ R * c) :
    Positive P k (boost T J) R := by
  have hz := H.at_zero
  have hl := H.logpos
  have ht := H.start
  refine ⟨⟨H.primes,div_self hz.ne',?_,le_rfl,hr,?_,?_⟩,?_⟩
  · intro s t hs _
    unfold boost
    rw [abs_of_nonneg (div_nonneg (ladder_nn ..) hz.le),abs_of_nonneg (div_nonneg (ladder_nn ..) hz.le)]
    exact div_le_div_of_nonneg_right (ladder_mono hs _ _) hz.le
  · intro s _ hs
    have hn : ladder T J s ≠ 0 := fun h => hs (by simp [boost,h])
    simpa [price] using (ladder_support ht hn).trans hw
  · unfold boost
    rw [budget_div,mass_div,←mul_div_assoc,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left H.ladder_budget (Nat.cast_nonneg k)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left H.ladder_mass_lower (by positivity : 0 ≤ R/8))
    field_simp
    linarith
  · intro s _
    exact div_nonneg (ladder_nn ..) hz.le

lemma gain_ratio {u : ℝ} (hu : L/2 ≤ u) :
    (J:ℝ)^2 * c^2 * T / (16 * C) ≤ u * (gain P (boost T J) ^ 2 / mass P (boost T J)) := by
  have hz := H.at_zero
  have hl := H.logpos
  have hc := H.low
  have hC := H.high
  have ht := H.start
  have hm := H.ladder_pos
  unfold boost
  rw [gain_div,mass_div,div_pow,div_div_div_cancel_right₀ (by positivity : ladder T J ∅ ^ 2 ≠ 0)]
  calc
    _ = L/2 * ((J * (c*T/L))^2 / (8*(C*T/L))) := by field_simp; ring
    _ ≤ _ := mul_le_mul hu (div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (by positivity) H.ladder_gain _) hm H.ladder_mass)
      (by positivity) (by linarith)

lemma amount_lower (hj : L/16 ≤ J) (ht : 64 ≤ c*T) :
    c*T/32 ≤ amount P T J := by
  have hl := H.logpos
  have hh := mul_le_mul_of_nonneg_right hj (div_pos (mul_pos H.low H.start) hl).le
  rw [show L/16 * (c*T/L) = c*T/16 by field_simp] at hh
  unfold amount
  linarith only [ht,hh,H.ladder_gain,ladder_le T J ∅]

lemma bad (hj : L/16 ≤ J) (hj' : (J:ℝ) ≤ L) (ht : 64 ≤ c*T)
    (hr : 0 < R) (hβ : 0 < β)
    (hw : ∀ s ⊆ P, cost s ≤ 2^J * T → price b s ≤ R/2 ∧ β * price b s ≤ 1)
    (hk : (k:ℝ) * (4096*C/c^2) ≤ R/8) :
    Cancels P k (cancel P T J) b β R := by
  have hlow := H.amount_lower hj ht
  have hpos : 0 < amount P T J := by linarith
  have hl := H.logpos
  have hc := H.low
  have hC := H.high
  have ht' := H.start
  have hone : cancel P T J ∅ = 1 := by simp [cancel]
  have hsup : ∀ s ⊆ P, cancel P T J s ≠ 0 → cost s ≤ 2^J*T := by
    intro s _ hs
    by_cases h : s = ∅
    · subst s; simp [cost]; positivity
    exact ladder_support ht' (fun he => hs (by simp [cancel,h,he]))
  refine ⟨⟨H.primes,hone,?_,H.free,hr,fun s hs hn => (hw s hs (hsup _ hs hn)).1,?_⟩,
    cancel_zero hpos,?_,hβ,fun s hs hn => (hw s hs (hsup _ hs hn)).2⟩
  · intro s t hs _
    have ht1 (u : Finset ℕ) (hu : u ≠ ∅) :
        |cancel P T J u| = ladder T J u / amount P T J := by
      rw [cancel,ite_eq_right hu,abs_neg,abs_of_nonneg (div_nonneg (ladder_nn ..) hpos.le)]
    by_cases h : t = ∅
    · subst t
      rw [subset_empty.mp hs]
    rw [ht1 _ h]
    by_cases he : s = ∅
    · rw [he,hone,abs_one,div_le_one hpos]
      linarith only [hlow,ht,ladder_le T J t]
    rw [ht1 _ he]
    exact div_le_div_of_nonneg_right (ladder_mono hs _ _) hpos.le
  · rw [cancel_budget]
    apply le_trans _ (hk.trans (le_mul_of_one_le_right (by positivity) (mass_one H.primes hone)))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    calc
      _ ≤ 4 * L * (C*T^2/L) / (c*T/32)^2 := by
        apply div_le_div₀ (by positivity) (H.ladder_budget.trans (by gcongr)) (by positivity)
        gcongr
      _ = _ := by field_simp; ring
  intro s _ hs
  rw [cancel,ite_eq_right hs]
  exact neg_nonpos.mpr (div_nonneg (ladder_nn ..) hpos.le)

end LayerBounds
end
end Goldbach.Weights
