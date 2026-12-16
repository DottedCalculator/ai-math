import Analytic.Triple.Count

/-! # A single averaging set for a finite collection of signals -/
namespace Goldbach.Triple
open Finset Real
noncomputable section

variable {m v t J L : ℕ} {C ε : ℝ} {F : Finset Signal} {B : Finset ℕ}

lemma parameters (_hc : Arithmetic C) (he : 0 < ε) :
    ∃ t J : ℕ, 4 ≤ t ∧ 16 ≤ J ∧ 3*tolerance C t J ≤ ε := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 4 (6*tailBound C/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hsmall : tailBound C/t ≤ ε/6 := by
    rw [div_le_div_iff₀ ht0 (by norm_num)]
    linarith only [(div_lt_iff₀ he).mp h₂]
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 16 (6*budget C*t^83*(48*27)/ε))
  obtain ⟨hj,hb⟩ := max_lt_iff.mp hJ
  have hj0 : 0 < (J:ℝ) := by linarith
  have hbig : budget C*t^83*(48/J*27) ≤ ε/6 := by
    rw [show budget C*t^83*(48/J*27) = (budget C*t^83*(48*27))/J by ring]
    rw [div_le_div_iff₀ hj0 (by norm_num)]
    linarith only [(div_lt_iff₀ he).mp hb]
  refine ⟨t,J,by exact_mod_cast h₁.le,by exact_mod_cast hj.le,?_⟩
  rw [tolerance]; linarith

open Classical in
def frequencies (F : Finset Signal) (m t : ℕ) := F.biUnion (fun f => spectrum m f t)

lemma frequency_count (hc : Arithmetic C) (hF : F.card ≤ L)
    (hf : ∀ f ∈ F, Restricted m t C f) :
    (frequencies F m t).card ≤ ⌈(L:ℝ)*(budget C*t^83)⌉₊ := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  have hb : 0 ≤ budget C := by linarith [budget_big hc]
  calc
    _ ≤ ((∑ f ∈ F, (spectrum m f t).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _ ∈ F, budget C*t^83 := by
      rw [Nat.cast_sum]; exact sum_le_sum fun _ h => (hf _ h).large
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) (by positivity)

def Transferred (m : ℕ) (ε : ℝ) (F : Finset Signal) (B : Finset ℕ) :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ h ∈ F, ∀ N : ℕ,
    m * count m N (smooth m B f) (smooth m B g) (smooth m B h) ≤ m * count m N f g h + ε

theorem transfer (hc : Arithmetic C) (he : 0 < ε) (L : ℕ) :
    ∃ t : ℕ, 4 ≤ t ∧ ∃ A : ℝ, 0 < A ∧
      ∀ v : ℕ, 0 < v → ∀ F : Finset Signal, F.card ≤ L →
        (∀ f ∈ F, Restricted (32*v) t C f) →
        ∃ B : Finset ℕ, B ⊆ Icc 1 v ∧ 0 < B.card ∧
          ((32*v:ℕ):ℝ)/B.card ≤ A ∧ Transferred (32*v) ε F B := by
  classical
  obtain ⟨t,J,ht,hj,htol⟩ := parameters hc he
  let M := ⌈(L:ℝ)*(budget C*t^83)⌉₊
  have hj0 : 0 < J := by omega
  refine ⟨t,ht,widthCost J M,by unfold widthCost; positivity,?_⟩
  intro v hv F hF hf
  obtain ⟨B,hB,hb,hcost,hfreq⟩ := shifts hv hj (frequency_count hc hF hf)
  refine ⟨B,hB,hb,hcost,?_⟩
  have hl (f : Signal) (h : f ∈ F) :
      (∑ i ∈ range (32*v), lossTerm (32*v) B f i) ≤ tolerance C t J :=
    loss_bound (hf f h) fun i hi => hfreq _ (mem_biUnion.mpr ⟨f,h,hi⟩)
  intro f h₁ g h₂ h h₃ N
  have hs : B ⊆ range (32*v) := by
    intro i hi
    exact mem_range.mpr (by have := (mem_Icc.mp (hB hi)).2; omega)
  have he := count_change (by positivity) hs N f g h
  linarith only [(abs_le.mp he).1,hl f h₁,hl g h₂,hl h h₃,htol]

end
end Goldbach.Triple
