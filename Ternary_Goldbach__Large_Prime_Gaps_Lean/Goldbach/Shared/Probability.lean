import Goldbach.Mass
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Independent choices from finite distributions -/
namespace Goldbach.Shared
open Finset
noncomputable section

structure Distribution (ι : Type) where
  μ : ι → Mass
  prob : ∀ i, (μ i).total = 1

namespace Distribution
open Classical
variable {ι : Type} [Fintype ι] (D : Distribution ι)

def space := Fintype.piFinset (fun i => (D.μ i).carrier)
def weight (f : ι → ℕ) := ∏ i, (D.μ i).w (f i)
def chance (A : (ι → ℕ) → Prop) :=
  ∑ f ∈ D.space, if A f then D.weight f else 0

lemma support {f : ι → ℕ} (hf : f ∈ D.space) (i : ι) : f i ∈ (D.μ i).carrier :=
  Fintype.mem_piFinset.mp hf i

lemma nn {f : ι → ℕ} (hf : f ∈ D.space) : 0 ≤ D.weight f :=
  prod_nonneg fun i _ => (D.μ i).nonneg _ (D.support hf i)

lemma total : ∑ f ∈ D.space, D.weight f = 1 := by
  have h : ∏ i, (D.μ i).total = 1 := by simp [D.prob]
  unfold Mass.total at h
  rw [prod_univ_sum] at h
  exact h

lemma avoid {A : (ι → ℕ) → Prop} (h : D.chance A < 1) :
    ∃ f ∈ D.space, ¬A f := by
  by_contra! he
  apply h.not_ge
  rw [←D.total]
  exact (sum_congr rfl fun f hf => (ite_eq_left (he f hf)).symm).le

lemma union_le {κ : Type} (T : Finset κ) {A : (ι → ℕ) → Prop}
    (B : κ → (ι → ℕ) → Prop) (h : ∀ f ∈ D.space, A f → ∃ i ∈ T, B i f) :
    D.chance A ≤ ∑ i ∈ T, D.chance (B i) := by
  unfold chance
  rw [sum_comm (s:=T)]
  apply sum_le_sum
  intro f hf
  have hn := D.nn hf
  have hh : ∀ i ∈ T, 0 ≤ if B i f then D.weight f else 0 :=
    fun _ _ => by split <;> first | exact le_rfl | exact hn
  split
  · next ha =>
    obtain ⟨i,hi,he⟩ := h f hf ha
    exact (ite_eq_left he).symm.le.trans (single_le_sum hh hi)
  exact sum_nonneg hh

lemma or_le (A B : (ι → ℕ) → Prop) :
    D.chance (fun f => A f ∨ B f) ≤ D.chance A + D.chance B := by
  unfold chance
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro f hf
  have hn := D.nn hf
  by_cases ha : A f <;> by_cases hb : B f <;> simp [ha,hb,hn]

lemma independent (P : ι → ℕ → Prop) :
    D.chance (fun f => ∀ i, P i (f i)) = ∏ i, ((D.μ i).restrict (P i)).total := by
  simp_rw [Mass.restrict_total]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro f _
  by_cases h : ∀ i, P i (f i)
  · rw [ite_eq_left h]
    exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

omit [Fintype ι] in
lemma restrict_all (i : ι) : ((D.μ i).restrict (fun _ => True)).total = 1 := by
  rw [Mass.restrict_total]; simpa [Mass.total] using D.prob i

lemma independent_on (S : Finset ι) (P : ι → ℕ → Prop) :
    D.chance (fun f => ∀ i ∈ S, P i (f i)) =
      ∏ i ∈ S, ((D.μ i).restrict (P i)).total := by
  rw [show (fun f : ι → ℕ => ∀ i ∈ S, P i (f i)) =
    (fun f => ∀ i, (fun j n => j ∈ S → P j n) i (f i)) from rfl,
    D.independent (fun j n => j ∈ S → P j n)]
  have he : ∀ i ∈ (univ : Finset ι),
      ((D.μ i).restrict (fun n => i ∈ S → P i n)).total =
        if i ∈ S then ((D.μ i).restrict (P i)).total else 1 := by
    intro i _
    by_cases h : i ∈ S <;> simp [h,D.restrict_all]
  rw [prod_congr rfl he,prod_ite_mem,univ_inter]

lemma pair {i j : ι} (h : i ≠ j) (P Q : ℕ → Prop) :
    D.chance (fun f => P (f i) ∧ Q (f j)) =
      ((D.μ i).restrict P).total * ((D.μ j).restrict Q).total := by
  let F := fun a : ι => if a = i then P else Q
  have he : (fun f : ι → ℕ => P (f i) ∧ Q (f j)) =
      (fun f => ∀ a ∈ ({i,j} : Finset ι), F a (f a)) := by
    funext f
    simp [F,h.symm]
  rw [he,D.independent_on,prod_insert (by simpa using h),prod_singleton]
  simp [F,h.symm]

lemma many_fail {w : ℝ} (hw : 0 ≤ w) (P : ι → ℕ → Prop)
    (hP : ∀ i, ((D.μ i).restrict (P i)).total ≤ w) (a : ℕ) :
    D.chance (fun f => ∃ T : Finset ι, T.card = a ∧ ∀ i ∈ T, P i (f i)) ≤
      ((Fintype.card ι:ℝ) * w)^a := by
  apply (D.union_le (univ.powersetCard a) (fun S f => ∀ i ∈ S, P i (f i))
    (by rintro f _ ⟨T,ht,h⟩; exact ⟨T,mem_powersetCard.mpr ⟨subset_univ _,ht⟩,h⟩)).trans
  calc
    _ ≤ ∑ _ ∈ (univ : Finset ι).powersetCard a, w^a := by
      apply sum_le_sum
      intro T ht
      rw [D.independent_on,← (mem_powersetCard.mp ht).2,←prod_const]
      exact prod_le_prod₀ (fun _ _ => Mass.total_nonneg _) (fun i _ => hP i)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.choose_le_pow (Fintype.card ι) a

end Distribution
end
end Goldbach.Shared
