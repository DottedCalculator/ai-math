import Goldbach.Weights.Leakage

/-! # Preserving the small leakage bound under a twist away from the large primes -/
namespace Goldbach.Weights
open Finset
noncomputable section

variable {U : Flags} {P S B : Finset ℕ} {K : Kernel} {v : Flag → ℝ}
  {f E F : Flags → ℝ} {err : ℕ → ℝ}

/-- A prescribed set of twisted primes S must be used in every term.
The loss from those primes factors out, including in the leakage term. -/
theorem forced_envelope (hU : HasCols U P) (hv : ∀ a ∈ U, 0 ≤ v a)
    (hf : Dominates U E f) (hE : Decreasing U E)
    (hf' : Dominates U F f) (hF : DecreasesIn U F (P \ B)) (hb : B ⊆ P)
    (hs : S ⊆ P \ B)
    (h : ∀ p ∈ P, columnNorm U (errorKernel K v S) p ≤ err p) :
    ‖form U P K f f‖ ≤ (∏ p ∈ S, err p) * ((∏ p ∈ P \ S, (1+err p)) *
      (energy U v F + (∑ p ∈ B, err p) * energy U v E)) := by
  let R := errorKernel K v S
  have he : ∀ p ∈ P, 0 ≤ err p := fun p hp => (columnNorm_nonneg U R p).trans (h p hp)
  have hp : 0 ≤ energy U v E := energy_nonneg hv _
  have hp' : 0 ≤ energy U v F := energy_nonneg hv _
  have hS := hs.trans sdiff_subset
  have heS : 0 ≤ ∏ p ∈ S, err p := prod_nonneg fun p hm => he p (hS hm)
  let charge := fun (T : Finset ℕ) p => if p ∈ T then ∏ q ∈ T, err q else 0
  have paid : (∑ T ∈ (P \ S).powerset, ∑ p ∈ B, charge T p) ≤
      (∑ p ∈ B, err p) * ∏ p ∈ P \ S, (1+err p) := by
    rw [sum_comm,sum_mul]
    apply sum_le_sum
    intro p hm
    exact charge_one _ err p (mem_sdiff.mpr ⟨hb hm,fun hm' => (mem_sdiff.mp (hs hm')).2 hm⟩)
      (fun p h => he p (mem_sdiff.mp h).1)
  rw [expand_form U K v f f hS]
  calc
    _ ≤ (∏ p ∈ S, err p) * ∑ T ∈ (P \ S).powerset,
        ((∏ q ∈ T, err q) * energy U v F + (∑ p ∈ B, charge T p) * energy U v E) := by
      rw [mul_sum]
      apply norm_sum_le_of_le
      intro T ht
      have ht' := mem_powerset.mp ht
      have hT := ht'.trans sdiff_subset
      have hst : S ∪ T ⊆ P := union_subset hS hT
      have hd : Disjoint S T := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (ht' hq)).2 hp
      have hnn : 0 ≤ ∏ q ∈ T, err q := prod_nonneg fun _ hq => he _ (hT hq)
      have hc : ∀ p ∈ B, 0 ≤ charge T p := fun p _ => by unfold charge; split <;> positivity
      by_cases htb : T ⊆ P \ B
      · apply le_trans _ (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg (sum_nonneg hc) hp)) heS)
        rw [←mul_assoc,←prod_union hd]
        have hdec : DecreasesIn U F (S ∪ T) := fun p h => hF p (union_subset hs htb h)
        apply (mixed_bound_on (splice R v (S ∪ T)) hU hv hf' hf' hdec hst
          (fun p _ hh => by simp [splice,hh])).trans
        apply mul_le_mul_of_nonneg_right _ hp'
        apply prod_le_prod₀ (fun _ _ => columnNorm_nonneg ..)
        intro p hh
        simpa only [columnNorm,splice,ite_eq_left hh,R] using h p (hst hh)
      obtain ⟨p,hpt,hpb⟩ := not_subset.mp htb
      have hm : p ∈ B := by
        by_contra hh; exact hpb (mem_sdiff.mpr ⟨hT hpt,hh⟩)
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hnn hp')) heS)
      apply (mixed hU hv hf hf hE hst (K:=R) (err:=err) (fun i h' => h i (hst h'))).trans
      rw [prod_union hd,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ heS
      apply mul_le_mul_of_nonneg_right _ hp
      exact le_trans (le_of_eq (show (∏ q ∈ T, err q) = charge T p from
        (ite_eq_left hpt).symm)) (single_le_sum hc hm)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ heS
      rw [sum_add_distrib,←sum_mul,←sum_mul,←prod_one_add]
      linarith only [mul_le_mul_of_nonneg_right paid hp]

end
end Goldbach.Weights
