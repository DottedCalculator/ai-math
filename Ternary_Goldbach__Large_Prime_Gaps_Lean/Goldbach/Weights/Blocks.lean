import Goldbach.Schur
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite products indexed by labelled prime divisors

A flag (i,p) selects the factor at p for label i. Its finite subsets can
be decomposed either by labels (for scalar weights) or by primes (for
orthogonality). Multiple labels may select the same prime.
-/
namespace Goldbach.Weights
open Finset
abbrev Flag := ℕ × ℕ
abbrev Flags := Finset Flag

variable {α β : Type*} [DecidableEq β]

def slice (f : α → β) (U : Finset α) (i : β) := U.filter (fun a => f a = i)

def rest (f : α → β) (U : Finset α) (i : β) := U.filter (fun a => f a ≠ i)

@[simp] lemma mem_slice {f : α → β} {a : α} {U : Finset α} {i : β} :
    a ∈ slice f U i ↔ a ∈ U ∧ f a = i := mem_filter

@[simp] lemma mem_rest {f : α → β} {a : α} {U : Finset α} {i : β} :
    a ∈ rest f U i ↔ a ∈ U ∧ f a ≠ i := mem_filter

lemma slice_sub (f : α → β) (U : Finset α) (i : β) : slice f U i ⊆ U :=
  filter_subset .. 

lemma rest_sub (f : α → β) (U : Finset α) (i : β) : rest f U i ⊆ U :=
  filter_subset .. 

variable [DecidableEq α]

omit [DecidableEq α] in
lemma separate (f : α → β) (U : Finset α) (i : β) :
    Disjoint (slice f U i) (rest f U i) :=
  disjoint_left.mpr fun _ ha hb => (mem_rest.mp hb).2 (mem_slice.mp ha).2

lemma recombine (f : α → β) (U : Finset α) (i : β) :
    slice f U i ∪ rest f U i = U :=
  filter_union_filter_not_eq _ _

lemma split_subsets {R : Type*} [AddCommMonoid R]
    {U V : Finset α} (hd : Disjoint U V) (g : Finset α → R) :
    ∑ A ∈ (U ∪ V).powerset, g A =
      ∑ B ∈ U.powerset, ∑ C ∈ V.powerset, g (B ∪ C) := by
  rw [←sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun s _ => (s ∩ U,s ∩ V)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hB,hC⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hB) (mem_powerset.mp hC))
  · intro s _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨B,C⟩ hp
    obtain ⟨hB,hC⟩ := mem_product.mp hp
    have h₁ := mem_powerset.mp hB
    have h₂ := mem_powerset.mp hC
    apply Prod.ext
    · change (B ∪ C) ∩ U = B
      rw [union_inter_distrib_right,inter_eq_left.mpr h₁,
        disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h₂), union_empty]
    change (B ∪ C) ∩ V = C
    rw [union_inter_distrib_right,inter_eq_left.mpr h₂,
      disjoint_iff_inter_eq_empty.mp (hd.mono_left h₁),empty_union]
  · intro s hs
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hs)]

lemma sum_split {R : Type*} [AddCommMonoid R]
    (f : α → β) (U : Finset α) (i : β) (g : Finset α → R) :
    ∑ A ∈ U.powerset, g A =
      ∑ B ∈ (slice f U i).powerset, ∑ C ∈ (rest f U i).powerset, g (B ∪ C) := by
  simpa only [recombine] using split_subsets (separate f U i) g

lemma slice_here {f : α → β} {A B U : Finset α} {i : β}
    (ha : A ⊆ slice f U i) (hb : B ⊆ rest f U i) : slice f (A ∪ B) i = A := by
  ext a
  rw [mem_slice,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun h' => (mem_rest.mp (hb h')).2 h.2),
    fun h => ⟨Or.inl h,(mem_slice.mp (ha h)).2⟩⟩

lemma slice_there {f : α → β} {A U : Finset α} (B : Finset α) {i j : β}
    (ha : A ⊆ slice f U i) (hne : j ≠ i) : slice f (A ∪ B) j = slice f B j := by
  ext a
  rw [mem_slice,mem_slice,mem_union]
  exact ⟨fun h => ⟨h.1.resolve_left (fun h' =>
    hne (h.2.symm.trans (mem_slice.mp (ha h')).2)),h.2⟩,fun h => ⟨Or.inr h.1,h.2⟩⟩

omit [DecidableEq α] in
lemma maps_rest {f : α → β} {U : Finset α} {I : Finset β} {i : β}
    (hm : ∀ a ∈ U, f a ∈ insert i I) :
    ∀ a ∈ rest f U i, f a ∈ I :=
  fun a ha => (mem_insert.mp (hm a (mem_rest.mp ha).1)).resolve_left (mem_rest.mp ha).2

omit [DecidableEq α] in
lemma slice_rest {f : α → β} {U : Finset α} {i j : β}
    (hne : j ≠ i) : slice f (rest f U i) j = slice f U j := by
  ext a
  simp only [mem_slice,mem_rest]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hne⟩,h.2⟩⟩

theorem factorize {R : Type*} [CommSemiring R]
    (f : α → β) (I : Finset β) (U : Finset α) (hm : ∀ a ∈ U, f a ∈ I)
    (g : β → Finset α → R) :
    ∑ A ∈ U.powerset, ∏ i ∈ I, g i (slice f A i) =
      ∏ i ∈ I, ∑ A ∈ (slice f U i).powerset, g i A := by
  induction I using Finset.induction_on generalizing U with
  | empty =>
    have h : U = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => notMem_empty _ (hm a ha)
    simp [h]
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_split f U i,sum_mul]
    apply sum_congr rfl
    intro A hA
    have ha := mem_powerset.mp hA
    have hh := ih _ (maps_rest hm)
    have he : (∏ j ∈ I, ∑ B ∈ (slice f (rest f U i) j).powerset, g j B) =
        ∏ j ∈ I, ∑ B ∈ (slice f U j).powerset, g j B := by
      apply prod_congr rfl
      intro j hj
      rw [slice_rest (show j ≠ i by rintro rfl; contradiction)]
    rw [← he,←hh,mul_sum]
    apply sum_congr rfl
    intro B hB
    rw [prod_insert hi, slice_here ha (mem_powerset.mp hB)]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [slice_there B ha (by rintro rfl; contradiction)]

abbrev row := slice (Prod.fst : Flag → ℕ)
abbrev col := slice (Prod.snd : Flag → ℕ)
abbrev dropRow := rest (Prod.fst : Flag → ℕ)
abbrev dropCol := rest (Prod.snd : Flag → ℕ)

end Goldbach.Weights
