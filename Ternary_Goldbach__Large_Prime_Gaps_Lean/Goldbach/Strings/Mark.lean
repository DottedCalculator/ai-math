import Goldbach.Strings.Block

/-! # Mark a string relative to a single row measure -/
namespace Goldbach.Strings
open Finset
noncomputable section

def scaleK (k : ℕ) := 2^k*k

lemma scaleK_pos {k : ℕ} (hk : 0 < k) : 0 < scaleK k := by unfold scaleK; positivity

structure Counts (σ : Side) (D m : ℕ) (T : Finset ℕ) (μ : Mass) : Prop where
  prob : μ.total = 1
  mean : (m:ℝ) + 2 ≤ μ.avg (fun x => ((primesAt σ x T).card:ℝ))
  leak : μ.avg (fun x => ind (¬Clean σ x D T)) * T.card ≤ 1

variable {σ : Side} {T : Finset ℕ} {D m x : ℕ} {R : ℝ} {μ : Mass}

lemma point_bound (hx : D ≤ x) (hb : ∀ i ∈ T, i ≤ D) (hsep : Apart T R)
    (hr : R < D) (m : ℕ) :
    ((primesAt σ x T).card:ℝ) ≤ m + ind (¬Clean σ x D T) * T.card +
       (∑ U ∈ T.powersetCard m, ind (Block σ R U x)) * T.card := by
  have hnn : 0 ≤ ∑ U ∈ T.powersetCard m, ind (Block σ R U x) :=
    sum_nonneg fun _ _ => ind_nonneg _
  have hc : ((primesAt σ x T).card:ℝ) ≤ T.card := by
    exact_mod_cast (card_filter_le T (fun i => Nat.Prime (σ.atPos x i)))
  have hn : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
  by_cases hbad : ¬Clean σ x D T
  · rw [ind,ite_eq_left hbad]
    linarith [mul_nonneg hnn hn,Nat.cast_nonneg (α:=ℝ) m]
  rw [ind,ite_eq_right hbad]
  by_cases hp : m ≤ (primesAt σ x T).card
  · obtain ⟨U,hU,hu⟩ := block_of_clean (not_not.mp hbad) hx hb hsep hr hp
    have h₁ : 1 ≤ ∑ V ∈ T.powersetCard m, ind (Block σ R V x) := by
      refine le_trans ?_ (single_le_sum (f:=fun V => ind (Block σ R V x))
        (fun _ _ => ind_nonneg _) hU)
      rw [ind,ite_eq_left hu]
    linarith [mul_le_mul_of_nonneg_right h₁ hn,Nat.cast_nonneg (α:=ℝ) m]
  have hl : ((primesAt σ x T).card:ℝ) ≤ m := Nat.cast_le.mpr (le_of_not_ge hp)
  linarith [mul_nonneg hnn hn]

theorem Counts.mark (h : Counts σ D m T μ) (hμ : μ.On (fun x => D ≤ x))
    (hb : ∀ i ∈ T, i ≤ D) (hsep : Apart T R) (hr : R < D) :
    ∃ U ∈ T.powersetCard m,
      1 ≤ (scaleK T.card:ℝ)^3 * (μ.restrict (Block σ R U)).total := by
  let f := fun U x => ind (Block σ R U x)
  have hh := μ.avg_mono (f:=fun x => ((primesAt σ x T).card:ℝ))
    (g:=fun x => (m:ℝ) + ind (¬Clean σ x D T) * T.card +
       (∑ U ∈ T.powersetCard m, f U x) * T.card)
    (fun x hx => point_bound (hμ x hx) hb hsep hr m)
  rw [Mass.avg_add,Mass.avg_add,Mass.avg_const,h.prob,Mass.avg_mul,Mass.avg_mul,
    Mass.avg_sum] at hh
  have hsum : 1 ≤ (∑ U ∈ T.powersetCard m, μ.avg (f U)) * T.card := by
    linarith only [h.mean,h.leak,hh]
  have hne : (T.powersetCard m).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty,zero_mul] at hsum
    norm_num at hsum
  obtain ⟨U,hU,hm⟩ := exists_max_image (T.powersetCard m) (fun U => μ.avg (f U)) hne
  have hbound := sum_le_card_nsmul (T.powersetCard m) (fun i => μ.avg (f i)) _ hm
  rw [nsmul_eq_mul] at hbound
  have hnn : 0 ≤ μ.avg (f U) :=
    sum_nonneg fun _ hx => mul_nonneg (μ.nonneg _ hx) (ind_nonneg _)
  have hcard : ((T.powersetCard m).card:ℝ) ≤ (2:ℝ)^T.card := by
    rw [←Nat.cast_ofNat (n:=2),←Nat.cast_pow,←card_powerset]
    exact Nat.cast_le.mpr (card_le_card (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1))
  have hmul := hsum.trans (mul_le_mul_of_nonneg_right
    (hbound.trans (mul_le_mul_of_nonneg_right hcard hnn)) (Nat.cast_nonneg _))
  have he : μ.avg (f U) = (μ.restrict (Block σ R U)).total := μ.ind_avg _
  refine ⟨U,hU,?_⟩
  have hle : (scaleK T.card:ℝ) ≤ (scaleK T.card:ℝ)^3 := by
    exact_mod_cast (show scaleK T.card ≤ (scaleK T.card)^3 by
      cases h : scaleK T.card with
      | zero => simp
      | succ k => exact le_self_pow₀ (by omega) (by decide))
  rw [←he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hle hnn)
  unfold scaleK
  push_cast
  linarith only [hmul]

end
end Goldbach.Strings
