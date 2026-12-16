import Goldbach.Window
import Goldbach.Schur

/-! # Weighted marking lemma for pairs (§6 and §9) -/

open Finset
namespace Goldbach
noncomputable section
open scoped Classical

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

lemma Mass.ind_avg (μ : Mass) (P : ℕ → Prop) :
    μ.avg (fun x => ind (P x)) = (μ.restrict P).total := by
  rw [Mass.restrict_total]
  unfold Mass.avg
  exact sum_congr rfl fun x _ => by unfold ind; split_ifs <;> simp_all

lemma Mass.reweight {μ : Mass} {P : ℕ → Prop} {L : ℝ} (hl : 0 < L)
    (h : 1 ≤ L * (μ.restrict P).total) :
    (μ.restrict P).normalize.total = 1 ∧ (μ.restrict P).normalize.Dominated μ L := by
  have hp : 0 < (μ.restrict P).total := pos_of_mul_pos_right (zero_lt_one.trans_le h) hl.le
  refine ⟨normalize_total hp,?_⟩
  intro f hf
  have le : (μ.restrict P).avg f ≤ μ.avg f := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) ?_
    exact fun x hx _ => mul_nonneg (μ.nonneg _ hx) (hf _)
  have nn : 0 ≤ μ.avg f := sum_nonneg fun x hx => mul_nonneg (μ.nonneg _ hx) (hf _)
  calc
    _ = (μ.restrict P).avg f / (μ.restrict P).total := by
      simp only [normalize,avg,div_eq_mul_inv,sum_mul,mul_right_comm]
    _ ≤ L * μ.avg f := by
      apply (div_le_iff₀ hp).mpr
      nlinarith only [le,mul_le_mul_of_nonneg_right h nn]

lemma Mass.restrict_cap {μ : Mass} {P : ℕ → Prop} {L u : ℝ} (hl : 0 < L)
    (h : 1 ≤ L * (μ.restrict P).total) (hu : μ.Cap u) :
    (μ.restrict P).normalize.Cap (u*L) := by
  have h₁ : (1:ℝ)/L ≤ (μ.restrict P).total := by
    rw [div_le_iff₀ hl, mul_comm]
    exact h
  have h₂ : (μ.restrict P).Cap u := fun i hi => hu _ (mem_restrict.mp hi).1
  simpa using cap_normalize h₂ h₁ (by positivity)

def marks (σ : Side) (R : ℝ) (e : Edge) (x : ℕ) := Pair (σ.base x e) (width e) R

/-- The two quantitative inputs from the sieve. With all primes counted as
good, the asymptotic mean can be taken > 4 and the leakage is o(1). -/
structure Moments (σ : Side) (D : ℕ) (T : Finset ℕ) (μ : Mass) : Prop where
  prob : μ.total = 1
  mean : 3 ≤ μ.avg (fun x => ((primesAt σ x T).card:ℝ))
  leak : μ.avg (fun x => ind (¬Clean σ x D T)) * T.card ≤ 1

variable {σ : Side} {S T : Finset ℕ} {d D : ℕ} {R : ℝ} {μ : Mass}

lemma pointwise_mark (F : Frame S d D) (hT : T ⊆ S) (hr : R < d)
    {x : ℕ} (hx : D ≤ x) :
    ((primesAt σ x T).card:ℝ) ≤ 1 + ind (¬Clean σ x D T) * T.card +
       (∑ e ∈ edges T, ind (marks σ R e x)) * T.card := by
  have hnn : 0 ≤ ∑ e ∈ edges T, ind (marks σ R e x) :=
    sum_nonneg fun _ _ => ind_nonneg _
  have hc : ((primesAt σ x T).card:ℝ) ≤ T.card := by
    exact_mod_cast (card_filter_le T (fun i => Nat.Prime (σ.atPos x i)))
  have hn : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
  by_cases hbad : ¬Clean σ x D T
  · rw [ind, ite_eq_left hbad]
    linarith [mul_nonneg hnn hn]
  rw [ind,ite_eq_right hbad]
  by_cases hp : 2 ≤ (primesAt σ x T).card
  · obtain ⟨e,he,hh⟩ := clean_pair F hT hx hr (not_not.mp hbad) hp
    have h₁ : 1 ≤ ∑ i ∈ edges T, ind (marks σ R i x) := by
      refine le_trans ?_ (single_le_sum (f := fun i => ind (marks σ R i x))
        (fun _ _ => ind_nonneg _) he)
      rw [ind,ite_eq_left (show marks σ R e x from hh)]
    linarith [mul_le_mul_of_nonneg_right h₁ hn]
  have : ((primesAt σ x T).card:ℝ) ≤ 1 := by
    exact_mod_cast (show (primesAt σ x T).card ≤ 1 by omega)
  linarith [mul_nonneg hnn hn]

/-- A single edge carries at least 1/k³ of the weight. This edge can be
fixed before either the other row or the third prime is chosen. -/
theorem Moments.mark (m : Moments σ D T μ) (F : Frame S d D) (hT : T ⊆ S)
    (hr : R < d) (hμ : μ.On (fun x => D ≤ x)) :
    ∃ e ∈ edges T, 1 ≤ (T.card:ℝ)^3 * (μ.restrict (marks σ R e)).total := by
  let f := fun e x => ind (marks σ R e x)
  have h : 3 ≤ μ.avg (fun x => 1 + ind (¬ Clean σ x D T) * T.card +
      (∑ e ∈ edges T, f e x) * T.card) :=
    m.mean.trans (μ.avg_mono fun x hx => pointwise_mark F hT hr (hμ x hx))
  rw [Mass.avg_add,Mass.avg_add,Mass.avg_const,m.prob,Mass.avg_mul,Mass.avg_mul,
    Mass.avg_sum] at h
  have hsum : 1 ≤ (∑ e ∈ edges T, μ.avg (f e)) * T.card := by linarith only [m.leak,h]
  have hne : (edges T).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty,zero_mul] at hsum
    norm_num at hsum
  obtain ⟨e,he,hm⟩ := exists_max_image (edges T) (fun i => μ.avg (f i)) hne
  have hbound := sum_le_card_nsmul (edges T) (fun i => μ.avg (f i)) _ hm
  rw [nsmul_eq_mul] at hbound
  have hnn : 0 ≤ μ.avg (f e) :=
    sum_nonneg fun _ hx => mul_nonneg (μ.nonneg _ hx) (ind_nonneg _)
  have hcard : ((edges T).card:ℝ) ≤ (T.card:ℝ)^2 := by exact_mod_cast edges_card_le T
  refine ⟨e,he,?_⟩
  have hfinal := hsum.trans (mul_le_mul_of_nonneg_right
    (hbound.trans (mul_le_mul_of_nonneg_right hcard hnn)) (Nat.cast_nonneg _))
  have hfe : μ.avg (f e) = (μ.restrict (marks σ R e)).total := μ.ind_avg _
  rw [hfe] at hfinal
  linarith only [hfinal]

end
end Goldbach
