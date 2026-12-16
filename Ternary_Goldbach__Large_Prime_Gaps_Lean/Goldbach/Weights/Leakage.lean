import Goldbach.Weights.Perturbation

/-!
# A two-scale L² bound

At primes outside B (where no deletion label is active), we only need the
envelope to decrease when those primes are removed. Thus we can keep the
small tail of the deletion polynomial. All other perturbations pay the
factor ∑_{p∈B} err p before we discard the tail condition.
-/
namespace Goldbach.Weights
open Finset
noncomputable section

variable {U : Flags} {P T B : Finset ℕ} {K : Kernel} {v : Flag → ℝ}
  {f E F : Flags → ℝ} {err : ℕ → ℝ}

lemma charge_one (P : Finset ℕ) (err : ℕ → ℝ) (p : ℕ) (hp : p ∈ P)
    (hn : ∀ q ∈ P, 0 ≤ err q) :
    (∑ T ∈ P.powerset, if p ∈ T then ∏ q ∈ T, err q else 0) ≤
      err p * ∏ q ∈ P, (1+err q) := by
  have he : P.powerset.filter (fun T => p ∈ T) =
      ((P.erase p).powerset.image (insert p)) := by
    ext T
    rw [mem_filter,mem_powerset,mem_image]
    constructor
    · rintro ⟨ht,hm⟩
      exact ⟨T.erase p,mem_powerset.mpr (erase_subset_erase _ ht), insert_erase hm⟩
    rintro ⟨A,ha,rfl⟩
    exact ⟨insert_subset hp ((mem_powerset.mp ha).trans (erase_subset ..)),mem_insert_self ..⟩
  have hinj : Set.InjOn (insert p) ((P.erase p).powerset : Set (Finset ℕ)) := by
    intro A ha B hb heq
    have hna : p ∉ A := fun h => (notMem_erase _ _) (mem_powerset.mp ha h)
    have hnb : p ∉ B := fun h => (notMem_erase _ _) (mem_powerset.mp hb h)
    simpa only [erase_insert hna,erase_insert hnb] using congrArg (fun t => t.erase p) heq
  rw [←sum_filter,he,sum_image hinj,prod_one_add]
  calc
    _ = err p * ∑ T ∈ (P.erase p).powerset, ∏ q ∈ T, err q := by
      rw [mul_sum]
      apply sum_congr rfl
      intro T ht
      exact prod_insert (fun h => (notMem_erase _ _) (mem_powerset.mp ht h))
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (powerset_mono.mpr (erase_subset ..)) (fun _ h _ => prod_nonneg fun _ h' =>
        hn _ (mem_powerset.mp h h'))) (hn _ hp)

theorem split_envelope (hU : HasCols U P) (hv : ∀ a ∈ U, 0 ≤ v a)
    (hf : Dominates U E f) (hE : Decreasing U E)
    (hf' : Dominates U F f) (hF : DecreasesIn U F (P \ B)) (hb : B ⊆ P)
    (h : ∀ p ∈ P, columnNorm U (errorKernel K v ∅) p ≤ err p) :
    ‖form U P K f f‖ ≤ (∏ p ∈ P, (1+err p)) *
      (energy U v F + (∑ p ∈ B, err p) * energy U v E) := by
  let R := errorKernel K v ∅
  have he : ∀ p ∈ P, 0 ≤ err p := fun p hp => (columnNorm_nonneg U R p).trans (h p hp)
  have hp : 0 ≤ energy U v E := energy_nonneg hv _
  have hp' : 0 ≤ energy U v F := energy_nonneg hv _
  let charge := fun (T : Finset ℕ) p => if p ∈ T then ∏ q ∈ T, err q else 0
  have paid : (∑ T ∈ P.powerset, ∑ p ∈ B, charge T p) ≤
      (∑ p ∈ B, err p) * ∏ p ∈ P, (1+err p) := by
    rw [sum_comm,sum_mul]
    exact sum_le_sum fun p hm => charge_one P err p (hb hm) he
  rw [expand_form U K v f f (empty_subset P),sdiff_empty]
  simp only [empty_union]
  calc
    _ ≤ ∑ T ∈ P.powerset, ((∏ q ∈ T, err q) * energy U v F +
        (∑ p ∈ B, charge T p) * energy U v E) := by
      apply norm_sum_le_of_le
      intro T ht
      have hT := mem_powerset.mp ht
      have hnn : 0 ≤ ∏ q ∈ T, err q := prod_nonneg fun _ hq => he _ (hT hq)
      have hc : ∀ p ∈ B, 0 ≤ charge T p := fun p _ => by unfold charge; split <;> positivity
      by_cases htb : T ⊆ P \ B
      · apply le_add_of_le_of_nonneg _ (mul_nonneg (sum_nonneg hc) hp)
        have hdec : DecreasesIn U F T := fun p h => hF p (htb h)
        apply (mixed_bound_on (splice R v T) hU hv hf' hf' hdec hT
          (fun p _ hh => by simp [splice,hh])).trans
        apply mul_le_mul_of_nonneg_right _ hp'
        apply prod_le_prod₀ (fun _ _ => columnNorm_nonneg ..)
        intro p hh
        simpa only [columnNorm,splice,ite_eq_left hh,R] using h p (hT hh)
      obtain ⟨p,hpt,hpb⟩ := not_subset.mp htb
      have hm : p ∈ B := by
        by_contra hh; exact hpb (mem_sdiff.mpr ⟨hT hpt,hh⟩)
      apply le_add_of_nonneg_of_le (mul_nonneg hnn hp')
      apply (mixed hU hv hf hf hE hT (K:=R) (err:=err) (fun i h' => h i (hT h'))).trans
      apply mul_le_mul_of_nonneg_right _ hp
      exact le_trans (le_of_eq (show (∏ q ∈ T, err q) = charge T p from (ite_eq_left hpt).symm)) (single_le_sum hc hm)
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul,←sum_mul,←prod_one_add]
      linarith only [mul_le_mul_of_nonneg_right paid hp]

end
end Goldbach.Weights
