import Goldbach.Weights.Blocks

/-!
# Tensor perturbation for a polynomial indexed by labelled divisors

For each prime the reference Gram matrix is diagonal. The mixed terms
allow an arbitrary matrix on a set of perturbed primes. Dropping these
primes from both flag sets only increases the coefficient envelope.
This gives a bound in terms of the diagonal mass, even for a very large
number of labels. All sets and estimates in this file are finite.
-/

namespace Goldbach.Weights
open Finset
noncomputable section

abbrev Kernel := ℕ → Flags → Flags → ℂ

def diag (v : Flag → ℝ) (A B : Flags) : ℂ :=
  if A = B then ↑(∏ a ∈ A, v a) else 0

def energy (U : Flags) (v : Flag → ℝ) (E : Flags → ℝ) :=
  ∑ A ∈ U.powerset, E A ^ 2 * ∏ a ∈ A, v a

def columnNorm (U : Flags) (K : Kernel) (p : ℕ) :=
  ∑ A ∈ (col U p).powerset, ∑ B ∈ (col U p).powerset, ‖K p A B‖

def term (P : Finset ℕ) (K : Kernel) (A B : Flags) : ℂ :=
  ∏ p ∈ P, K p (col A p) (col B p)

def form (U : Flags) (P : Finset ℕ) (K : Kernel) (f g : Flags → ℝ) : ℂ :=
  ∑ A ∈ U.powerset, ∑ B ∈ U.powerset, (f A:ℂ) * g B * term P K A B

def HasCols (U : Flags) (P : Finset ℕ) := ∀ a ∈ U, a.2 ∈ P

def Decreasing (U : Flags) (E : Flags → ℝ) :=
  ∀ A B : Flags, A ⊆ B → B ⊆ U → E B ≤ E A

def Dominates (U : Flags) (E f : Flags → ℝ) := ∀ A ⊆ U, |f A| ≤ E A

variable {U V A B : Flags} {P T : Finset ℕ} {v : Flag → ℝ} {E f g : Flags → ℝ}

lemma energy_mono (h : V ⊆ U) (hv : ∀ a ∈ U, 0 ≤ v a) (E : Flags → ℝ) :
    energy V v E ≤ energy U v E := by
  apply sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h)
  exact fun _ ha _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun _ h' => hv _ (mem_powerset.mp ha h'))

lemma energy_nonneg (hv : ∀ a ∈ U, 0 ≤ v a) (E : Flags → ℝ) : 0 ≤ energy U v E :=
  sum_nonneg fun _ ha => mul_nonneg (sq_nonneg _) (prod_nonneg fun _ h' => hv _ (mem_powerset.mp ha h'))

lemma columnNorm_nonneg (U : Flags) (K : Kernel) (p : ℕ) : 0 ≤ columnNorm U K p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

lemma diag_term (v : Flag → ℝ) (hU : HasCols U P) (ha : A ⊆ U) (hb : B ⊆ U) :
    term P (fun _ => diag v) A B = diag v A B := by
  by_cases h : A = B
  · subst B
    simp only [term,diag,ite_true,← Complex.ofReal_prod]
    exact congrArg (fun x : ℝ => (x:ℂ)) (prod_fiberwise_of_maps_to
      (g:=Prod.snd) (fun i hi => hU i (ha hi)) v)
  have hn : ∃ p ∈ P, col A p ≠ col B p := by
    by_contra! h'
    apply h
    ext i
    constructor
    · intro hi
      have hc : i ∈ col A i.2 := mem_slice.mpr ⟨hi,rfl⟩
      rw [h' _ (hU i (ha hi))] at hc
      exact (mem_slice.mp hc).1
    · intro hi
      have hc : i ∈ col B i.2 := mem_slice.mpr ⟨hi,rfl⟩
      rw [←h' _ (hU i (hb hi))] at hc
      exact (mem_slice.mp hc).1
  obtain ⟨p,hp,hn⟩ := hn
  rw [diag,ite_eq_right h]
  exact prod_eq_zero hp (ite_eq_right hn)

lemma diag_form (v : Flag → ℝ) (hU : HasCols U P) (f g : Flags → ℝ) :
    form U P (fun _ => diag v) f g =
      ↑(∑ A ∈ U.powerset, f A * g A * ∏ a ∈ A, v a : ℝ) := by
  rw [form,Complex.ofReal_sum]
  apply sum_congr rfl
  intro A hA
  rw [sum_eq_single_of_mem A hA]
  · rw [diag_term v hU (mem_powerset.mp hA) (mem_powerset.mp hA)]
    simp [diag]
  intro B hB hne
  rw [diag_term v hU (mem_powerset.mp hA) (mem_powerset.mp hB)]
  simp [diag,hne.symm]

lemma diag_energy (v : Flag → ℝ) (hU : HasCols U P) (f : Flags → ℝ) :
    form U P (fun _ => diag v) f f = (energy U v f:ℂ) := by
  rw [diag_form v hU]
  simp only [energy,sq]

lemma diag_le (hU : HasCols U P) (hv : ∀ a ∈ U, 0 ≤ v a)
    (hf : Dominates U E f) (hg : Dominates U E g) :
    ‖form U P (fun _ => diag v) f g‖ ≤ energy U v E := by
  rw [diag_form v hU, Complex.norm_real,Real.norm_eq_abs]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro A hA
  have ha := mem_powerset.mp hA
  have hn : 0 ≤ ∏ a ∈ A, v a := prod_nonneg fun _ h => hv _ (ha h)
  rw [abs_mul,abs_mul,abs_of_nonneg hn,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hf _ ha) (hg _ ha) (abs_nonneg _) ((abs_nonneg _).trans (hf _ ha))) hn

lemma split_form (U : Flags) (K : Kernel) (f g : Flags → ℝ) {p : ℕ} (hp : p ∉ P) :
    form U (insert p P) K f g =
    ∑ a ∈ (col U p).powerset, ∑ b ∈ (col U p).powerset,
      K p a b * form (dropCol U p) P K (fun A => f (a ∪ A)) (fun B => g (b ∪ B)) := by
  unfold form
  rw [sum_split Prod.snd U p]
  apply sum_congr rfl
  intro a ha
  conv_lhs => arg 2; ext; rw [sum_split Prod.snd U p]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [mul_sum]
  apply sum_congr rfl
  intro B hB
  have h₁ : a ⊆ col U p := mem_powerset.mp ha
  have h₂ : b ⊆ col U p := mem_powerset.mp hb
  have ht : term (insert p P) K (a ∪ A) (b ∪ B) = K p a b * term P K A B := by
    unfold term col
    rw [prod_insert hp,slice_here h₁ (mem_powerset.mp hA),slice_here h₂ (mem_powerset.mp hB)]
    congr 1
    apply prod_congr rfl
    intro q hq
    have hn : q ≠ p := ne_of_mem_of_not_mem hq hp
    rw [slice_there _ h₁ hn,slice_there _ h₂ hn]
  rw [ht]
  ring

/-- Needed only at the primes that are being perturbed. -/
def DecreasesIn (U : Flags) (E : Flags → ℝ) (T : Finset ℕ) : Prop :=
  ∀ p ∈ T, ∀ A ⊆ col U p, ∀ B ⊆ dropCol U p, E (A ∪ B) ≤ E B

lemma Decreasing.onCols (h : Decreasing U E) (T : Finset ℕ) : DecreasesIn U E T :=
  fun _ _ _ ha _ hb => h _ _ subset_union_right
    (union_subset (ha.trans (slice_sub ..)) (hb.trans (rest_sub ..)))

lemma Dominates.drop (hf : Dominates U E f) (hE : DecreasesIn U E T) {p : ℕ} (hp : p ∈ T)
    (ha : A ⊆ col U p) : Dominates (dropCol U p) E (fun X => f (A ∪ X)) := by
  intro X hX
  have hsub := union_subset (ha.trans (slice_sub ..)) (hX.trans (rest_sub ..))
  exact (hf _ hsub).trans (hE p hp _ ha X hX)

/-- Only columns from T may differ from the ideal diagonal. -/
theorem mixed_bound_on (K : Kernel) (hU : HasCols U P) (hv : ∀ a ∈ U, 0 ≤ v a)
    (hf : Dominates U E f) (hg : Dominates U E g) (hE : DecreasesIn U E T)
    (hT : T ⊆ P) (hd : ∀ p ∈ P, p ∉ T → K p = diag v) :
    ‖form U P K f g‖ ≤ (∏ p ∈ T, columnNorm U K p) * energy U v E := by
  induction T using Finset.induction_on generalizing U P f g with
  | empty =>
    rw [prod_empty,one_mul]
    have he : form U P K f g = form U P (fun _ => diag v) f g := by
      unfold form term
      refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
      congr 1
      exact prod_congr rfl fun p hp => by rw [hd p hp (notMem_empty _)]
    rw [he]
    exact diag_le hU hv hf hg
  | @insert p T hp ih =>
    have hpP := hT (mem_insert_self p T)
    let V := dropCol U p
    have sub : V ⊆ U := rest_sub ..
    have ht : T ⊆ P.erase p := by
      intro q hq
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hq hp,hT (mem_insert_of_mem hq)⟩
    have hm : HasCols V (P.erase p) := by
      intro a ha
      exact mem_erase.mpr ⟨(mem_rest.mp ha).2,hU a (sub ha)⟩
    have hfix : ∀ i ∈ P.erase p, i ∉ T → K i = diag v := by
      intro i hi hn
      exact hd _ (mem_erase.mp hi).2 (by simp [(mem_erase.mp hi).1,hn])
    have hfac : ∏ q ∈ T, columnNorm V K q = ∏ q ∈ T, columnNorm U K q := by
      apply prod_congr rfl
      intro q hq
      unfold columnNorm V dropCol col
      rw [slice_rest (ne_of_mem_of_not_mem hq hp)]
    have hbound : ∀ a ∈ (col U p).powerset, ∀ b ∈ (col U p).powerset,
        ‖form V (P.erase p) K (fun A => f (a ∪ A)) (fun B => g (b ∪ B))‖ ≤
          (∏ q ∈ T, columnNorm U K q) * energy U v E := by
      intro a ha b hb
      have hdec : DecreasesIn V E T := by
        intro i hi X hX Y hY
        apply hE i (mem_insert_of_mem hi) X _ Y
        · exact hY.trans (filter_subset_filter _ sub)
        · exact hX.trans (filter_subset_filter _ sub)
      have hh := ih hm (fun i hi => hv i (sub hi))
        (hf.drop hE (mem_insert_self ..) (mem_powerset.mp ha)) (hg.drop hE (mem_insert_self ..) (mem_powerset.mp hb))
        hdec ht hfix
      rw [hfac] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (energy_mono sub hv E)
        (prod_nonneg fun _ _ => columnNorm_nonneg ..))
    conv_lhs => rw [← insert_erase hpP,split_form _ _ _ _ (notMem_erase _ _)]
    rw [prod_insert hp,mul_assoc]
    conv_rhs => lhs; unfold columnNorm
    rw [sum_mul]
    apply norm_sum_le_of_le
    intro a ha
    rw [sum_mul]
    apply norm_sum_le_of_le
    intro b hb
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound a ha b hb) (norm_nonneg _)

theorem mixed_bound (K : Kernel) (hU : HasCols U P) (hv : ∀ a ∈ U, 0 ≤ v a)
    (hf : Dominates U E f) (hg : Dominates U E g) (hE : Decreasing U E)
    (hT : T ⊆ P) (hd : ∀ p ∈ P, p ∉ T → K p = diag v) :
    ‖form U P K f g‖ ≤ (∏ p ∈ T, columnNorm U K p) * energy U v E :=
  mixed_bound_on K hU hv hf hg (hE.onCols _) hT hd

end
end Goldbach.Weights
