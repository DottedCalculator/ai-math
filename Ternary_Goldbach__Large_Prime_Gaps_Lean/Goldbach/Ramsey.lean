import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Option

/-!
# Finite Ramsey selection with target-dependent failures (§14)

We order the vertices, so each edge is stored once. The second-row test
can be made for a separate target on each edge of a small clique, provided
their colours agree. The conclusion interchanges two quantifiers.
-/

namespace Goldbach
open Finset

abbrev Edge := ℕ × ℕ

def edges (S : Finset ℕ) : Finset Edge :=
  (S ×ˢ S).filter fun e => e.1 < e.2

@[simp] lemma mem_edges {e : Edge} {S : Finset ℕ} :
    e ∈ edges S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := by
  simp [edges, and_assoc]

lemma edges_mono {S T : Finset ℕ} (h : S ⊆ T) : edges S ⊆ edges T := by
  intro e he
  obtain ⟨a,b,c⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨h a,h b,c⟩

lemma edges_card_le (S : Finset ℕ) : (edges S).card ≤ S.card ^ 2 := by
  simpa [edges,sq] using card_filter_le (S ×ˢ S) (fun e : Edge => e.1 < e.2)

/-- A bound for thinning to a set on which an edge colour depends
only on the smaller endpoint. -/
def fanSize (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + r * fanSize r n

variable {β : Type*} [Fintype β] [Nonempty β]

private theorem fan (col : Edge → β) (n : ℕ) (S : Finset ℕ)
    (hS : fanSize (Fintype.card β) n ≤ S.card) :
    ∃ T ⊆ S, T.card = n ∧ ∃ f : ℕ → β, ∀ e ∈ edges T, col e = f e.1 := by
  classical
  induction n generalizing S with
  | zero => exact ⟨∅, empty_subset _, rfl, fun _ => Classical.arbitrary β, by simp [edges]⟩
  | succ n ih =>
    rw [fanSize] at hS
    have hs : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' hs
    have ha : a ∈ S := min'_mem S hs
    have hbound : (univ : Finset β).card * fanSize (Fintype.card β) n ≤
        (S.erase a).card := by
      rw [card_erase_of_mem ha, card_univ]; omega
    obtain ⟨c,_,hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := fun b => col (a,b)) (fun _ _ => mem_univ _) univ_nonempty hbound
    obtain ⟨T,hT,hcard,f,hf⟩ := ih _ hc
    have he : T ⊆ S.erase a := hT.trans (filter_subset ..)
    have hgt : ∀ b ∈ T, a < b := fun _ hb => S.min'_lt_of_mem_erase_min' hs (he hb)
    have hna : a ∉ T := fun h => lt_irrefl _ (hgt _ h)
    refine ⟨insert a T, insert_subset ha (he.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hna, hcard], fun i => if i = a then c else f i, ?_⟩
    rintro ⟨i,j⟩ hij
    simp only [mem_edges, mem_insert] at hij
    obtain ⟨hi,hj,hij⟩ := hij
    have hj' : j ∈ T := hj.resolve_left (by
      intro h
      rcases hi with rfl | hi
      · omega
      · have := hgt i hi; omega)
    rcases hi with rfl | hi
    · simpa using (mem_filter.mp (hT hj')).2
    · have hia := (hgt _ hi).ne'
      simpa [hia] using hf (i,j) (mem_edges.mpr ⟨hi,hj',hij⟩)

def ramseySize (r k : ℕ) := fanSize r (r * k)

theorem monochromatic (col : Edge → β) (k : ℕ) (S : Finset ℕ)
    (hS : ramseySize (Fintype.card β) k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ ∃ c, ∀ e ∈ edges T, col e = c := by
  classical
  obtain ⟨U,hU,hu,f,hf⟩ := fan col _ S hS
  have hb : (univ : Finset β).card * k ≤ U.card := by rw [hu,card_univ]
  obtain ⟨c,_,hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ => mem_univ _) univ_nonempty hb
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hc
  have htu : T ⊆ U := hT.trans (filter_subset ..)
  exact ⟨T,htu.trans hU,ht,c,fun e he =>
    (hf e (edges_mono htu he)).trans (mem_filter.mp (hT (mem_edges.mp he).1)).2⟩

/-- The marked edge works for *all* targets. The marking data can be
fixed before the targets are chosen, and a successful second witness can
depend on the target. -/
theorem universal_edge {k : ℕ} {S : Finset ℕ} {α : Type*} [Nonempty α]
    (color : α → β) (valid : α → Prop) (marked : Edge → Prop) (works : Edge → α → Prop)
    (hS : ramseySize (Fintype.card (Option β)) k ≤ S.card)
    (hit : ∀ T ⊆ S, T.card = k → ∃ e ∈ edges T, marked e)
    (answer : ∀ T ⊆ S, T.card = k → ∀ f : Edge → α, ∀ b : β,
      (∀ e ∈ edges T, valid (f e) ∧ color (f e) = b) →
      ∃ e ∈ edges T, works e (f e)) :
    ∃ e ∈ edges S, marked e ∧ ∀ n, valid n → works e n := by
  classical
  by_contra hn
  have bad : ∀ e, ∃ n, e ∈ edges S → marked e → valid n ∧ ¬ works e n := by
    intro e
    by_cases h : e ∈ edges S ∧ marked e
    · have hbad : ¬ ∀ n, valid n → works e n := fun hh => hn ⟨e,h.1,h.2,hh⟩
      simp only [not_forall] at hbad
      obtain ⟨n,hv,hno⟩ := hbad
      exact ⟨n,fun _ _ => ⟨hv,hno⟩⟩
    exact ⟨Classical.arbitrary α,fun he hm => (h ⟨he,hm⟩).elim⟩
  choose f hf using bad
  let col : Edge → Option β := fun e => if marked e then some (color (f e)) else none
  obtain ⟨T,hT,ht,c,hc⟩ := monochromatic col k S hS
  obtain ⟨e,he,hm⟩ := hit T hT ht
  have heq : some (color (f e)) = c := by simpa [col,hm] using hc e he
  have good : ∀ i ∈ edges T, marked i ∧ color (f i) = color (f e) := by
    intro i hi
    simpa [col] using (hc i hi).trans heq.symm
  obtain ⟨i,hi,hw⟩ := answer T hT ht f (color (f e))
    (fun j hj => ⟨(hf j (edges_mono hT hj) (good j hj).1).1,(good j hj).2⟩)
  exact (hf i (edges_mono hT hi) (good i hi).1).2 hw

end Goldbach
