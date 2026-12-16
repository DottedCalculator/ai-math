import Goldbach.Triple.Star

/-! # Three compatible marked pairs with a common difference -/
namespace Goldbach.Triple
open Finset

structure Alignment (K u v z : ℕ) : Prop where
  lt : u < v
  upper : v ≤ K
  middle : z+v ≤ K
  last : z+(v-u) ≤ K
  first_divides : v-u ∣ u
  last_divides : v-u ∣ z

def Selects (k K : ℕ) : Prop :=
  ∀ P Q R : Graph, Dense P k K → Dense Q k K → Dense R k K →
  ∃ u v z, Alignment K u v z ∧ P u v ∧ Q (z+u) (z+v) ∧ R z (z+(v-u))

theorem graph_selection (k : ℕ) :
    ∃ K, 2 ≤ K ∧ k ≤ K ∧ Selects k K := by
  classical
  let m := max 2 (max k (ramseySize (Fintype.card Bool) k))
  obtain ⟨L,hL,hstar⟩ := stars k m (le_max_left ..)
  have hm : 2 ≤ m ∧ k ≤ m := ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..)⟩
  refine ⟨L+L,by omega,by omega,?_⟩
  intro P Q R hP hQ hR
  have hR' : Dense R k L := fun T h h' => hR T (fun i hi => (h i hi).trans (Nat.le_add_right ..)) h'
  obtain ⟨z,V,H⟩ := hstar R hR'
  let col : Edge → Bool := fun e => decide (P e.1 e.2)
  obtain ⟨T,hT,ht,c,hc⟩ := monochromatic col k V
    (H.size.symm ▸ (show ramseySize (Fintype.card Bool) k ≤ m from
      (le_max_right ..).trans (le_max_right ..)))
  have bound (i : ℕ) (hi : i ∈ T) : i ≤ L := H.bound _ (hT hi)
  have hz := H.root
  obtain ⟨u,hu,v,hv,hlt,hp⟩ := hP T (fun i h => (bound i h).trans (Nat.le_add_right ..)) ht
  have hcolor : c = true :=
    (hc (u,v) (mem_edges.mpr ⟨hu,hv,hlt⟩)).symm.trans (decide_eq_true hp)
  have hcard : (T.image (z+·)).card = k :=
    (card_image_of_injective _ (add_right_injective z)).trans ht
  have hb : ∀ i ∈ T.image (z+·), i ≤ L+L := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact Nat.add_le_add hz (bound _ hj)
  obtain ⟨x,hx,y,hy,hxy,hq⟩ := hQ _ hb hcard
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hij := Nat.lt_of_add_lt_add_left hxy
  have h₁ : P i j := of_decide_eq_true
    ((hc (i,j) (mem_edges.mpr ⟨hi,hj,hij⟩)).trans hcolor)
  obtain ⟨h₂,h₃,h₄,h₅⟩ := H.edges _ (hT hi) _ (hT hj) hij
  exact ⟨i,j,z,⟨hij,(bound _ hj).trans (Nat.le_add_right ..),Nat.add_le_add hz (bound _ hj),
    h₄.trans (Nat.le_add_right ..),h₂,h₃⟩,h₁,hq,h₅⟩

end Goldbach.Triple
