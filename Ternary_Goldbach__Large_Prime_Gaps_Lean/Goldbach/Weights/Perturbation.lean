import Goldbach.Weights.Tensor
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Almost orthogonality and twisted moments

For unramified columns, use an exact expansion around the diagonal.
At each prime of a twisted frequency, keep the entire local matrix.
-/

namespace Goldbach.Weights
open Finset
noncomputable section

def splice (K : Kernel) (v : Flag → ℝ) (T : Finset ℕ) : Kernel :=
  fun p => if p ∈ T then K p else diag v

def errorKernel (K : Kernel) (v : Flag → ℝ) (S : Finset ℕ) : Kernel :=
  fun p a b => if p ∈ S then K p a b else K p a b - diag v a b

variable {U : Flags} {P S T : Finset ℕ} {K : Kernel} {v : Flag → ℝ}
  {f g E : Flags → ℝ} {err : ℕ → ℝ}

lemma mixed (hU : HasCols U P) (hv : ∀ a ∈ U, 0 ≤ v a)
    (hf : Dominates U E f) (hg : Dominates U E g) (hE : Decreasing U E)
    (hT : T ⊆ P) (h : ∀ p ∈ T, columnNorm U K p ≤ err p) :
    ‖form U P (splice K v T) f g‖ ≤ (∏ p ∈ T, err p) * energy U v E := by
  apply (mixed_bound _ hU hv hf hg hE hT (fun p _ hp => by simp [splice,hp])).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg hv _)
  apply prod_le_prod₀ (fun _ _ => columnNorm_nonneg ..)
  intro p hp
  simpa only [columnNorm,splice, ite_eq_left hp] using h p hp

lemma expand_term (P S : Finset ℕ) (K : Kernel) (v : Flag → ℝ) (A B : Flags) (hS : S ⊆ P) :
    term P K A B = ∑ T ∈ (P \ S).powerset,
      term P (splice (errorKernel K v S) v (S ∪ T)) A B := by
  let R := errorKernel K v S
  have h1 : ∏ p ∈ P \ S, K p (col A p) (col B p) =
      ∏ p ∈ P \ S, (R p (col A p) (col B p) + diag v (col A p) (col B p)) := by
    apply prod_congr rfl
    intro p hp
    simp [R,errorKernel,(mem_sdiff.mp hp).2]
  unfold term
  rw [←prod_sdiff hS, h1,prod_add,sum_mul]
  apply sum_congr rfl
  intro T hT
  have ht := mem_powerset.mp hT
  rw [←prod_sdiff hS]
  congr 1
  · conv_rhs => rw [←prod_sdiff ht,mul_comm]
    congr 1
    · apply prod_congr rfl
      intro p hp
      simp [splice,hp,R]
    apply prod_congr rfl
    intro p hp
    simp [splice,(mem_sdiff.mp hp).2,(mem_sdiff.mp (mem_sdiff.mp hp).1).2]
  apply prod_congr rfl
  intro p hp
  simp [splice,errorKernel,hp]

lemma expand_form (U : Flags) (K : Kernel) (v : Flag → ℝ) (f g : Flags → ℝ) (hS : S ⊆ P) :
    form U P K f g = ∑ T ∈ (P \ S).powerset,
      form U P (splice (errorKernel K v S) v (S ∪ T)) f g := by
  unfold form
  conv_lhs =>
    arg 2; ext A; arg 2; ext B; rw [expand_term P S K v A B hS,mul_sum]
  rw [sum_comm (s:=(P \ S).powerset)]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]

theorem form_bound (hU : HasCols U P) (hv : ∀ a ∈ U, 0 ≤ v a)
    (hf : Dominates U E f) (hg : Dominates U E g) (hE : Decreasing U E)
    (hS : S ⊆ P) (h : ∀ p ∈ P, columnNorm U (errorKernel K v S) p ≤ err p) :
    ‖form U P K f g‖ ≤
      (∏ p ∈ S, err p) * (∏ p ∈ P \ S, (1 + err p)) * energy U v E := by
  rw [expand_form U K v f g hS,prod_one_add,mul_sum,sum_mul]
  apply norm_sum_le_of_le
  intro T hT
  have ht := mem_powerset.mp hT
  have hsub : S ∪ T ⊆ P := union_subset hS (ht.trans sdiff_subset)
  have hd : Disjoint S T := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (ht hq)).2 hp
  rw [←prod_union hd]
  exact mixed hU hv hf hg hE hsub (fun _ hp => h _ (hsub hp))

theorem diagonal_error (hU : HasCols U P) (hv : ∀ a ∈ U, 0 ≤ v a)
    (hf : Dominates U E f) (hE : Decreasing U E)
    (h : ∀ p ∈ P, columnNorm U (errorKernel K v ∅) p ≤ err p) :
    ‖form U P K f f - (energy U v f:ℂ)‖ ≤
      ((∏ p ∈ P, (1 + err p)) - 1) * energy U v E := by
  rw [expand_form U K v f f (empty_subset P),sdiff_empty,prod_one_add]
  have he : ∅ ∈ P.powerset := mem_powerset.mpr (empty_subset _)
  have h0 : splice (errorKernel K v ∅) v (∅ ∪ ∅) = (fun _ => diag v) := by
    funext p; simp [splice]
  rw [←add_sum_erase _ _ he,h0,diag_energy v hU,add_sub_cancel_left,
      ← add_sum_erase _ (fun T => ∏ p ∈ T, err p) he,prod_empty,add_sub_cancel_left,sum_mul]
  apply norm_sum_le_of_le
  intro T hT
  rw [empty_union]
  have ht := mem_powerset.mp (mem_erase.mp hT).2
  exact mixed hU hv hf hf hE ht (fun p hp => h _ (ht hp))

lemma prod_bound {P : Finset ℕ} {b : ℕ → ℝ} (h : ∀ p ∈ P, 0 ≤ b p) :
    ∏ p ∈ P, (1+b p) ≤ Real.exp (∑ p ∈ P, b p) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun i hi => add_nonneg zero_le_one (h _ hi))
    (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p))

end
end Goldbach.Weights
