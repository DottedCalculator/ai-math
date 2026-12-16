import Goldbach.Strings.Cliques
import Mathlib.Data.Nat.Choose.Bounds

/-! # Count the distinct gap vectors

One vector, the first offset, and the unused positions recover the
whole layout. This accounts for the translation and for every choice
of the positions omitted from the two prime strings.
-/
namespace Goldbach.Strings
open Finset
noncomputable section

def code (n : ℕ) (U : Finset ℕ) : ℕ × Vector n :=
  if h : U.card = n+1 then (U.orderEmbOfFin h 0,gaps h) else (0,fun _ => 0)

variable {n K : ℕ} {Y : Finset ℕ} {b : Ban}

lemma code_inj {U V : Finset ℕ} (hu : U.card = n+1) (hv : V.card = n+1)
    (h : code n U = code n V) : U = V := by
  rw [code,code,dite_eq_left hu,dite_eq_left hv] at h
  exact gaps_inj hu hv (Prod.mk.inj h).2 (Prod.mk.inj h).1

lemma pack_bound
    (U : Finset ℕ → Finset ℕ)
    (hs : ∀ S ∈ layouts Y b K, U S ⊆ S)
    (hc : ∀ S ∈ layouts Y b K, (U S).card = n+1) :
    (layouts Y b K).card ≤
      ((layouts Y b K).image (fun S => (code n (U S)).2)).card *
        (Y.card * Y.card^(K-(n+1))) := by
  let T := layouts Y b K
  let G := T.image (fun S => (code n (U S)).2)
  have hbound : T.card ≤ (G ×ˢ (Y ×ˢ Y.powersetCard (K-(n+1)))).card := by
    apply card_le_card_of_injOn (fun S => ((code n (U S)).2,(code n (U S)).1,S \ U S))
    · intro S hS
      obtain ⟨hY,hcard,_⟩ := mem_layouts.mp hS
      refine mem_product.mpr ⟨mem_image_of_mem _ hS,mem_product.mpr ⟨?_,?_⟩⟩
      · change (code n (U S)).1 ∈ Y
        rw [code,dite_eq_left (hc _ hS)]
        exact hY (hs _ hS (orderEmbOfFin_mem ..))
      refine mem_powersetCard.mpr ⟨sdiff_subset.trans hY,?_⟩
      rw [card_sdiff_of_subset (hs _ hS),hcard,hc _ hS]
    intro S hS V hV he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₂
    have hu := code_inj (hc _ hS) (hc _ hV) (Prod.ext h₃ h₁)
    calc
      _ = (S \ U S) ∪ U S := (sdiff_union_of_subset (hs _ hS)).symm
      _ = (V \ U V) ∪ U V := by rw [h₄,hu]
      _ = V := sdiff_union_of_subset (hs _ hV)
  rw [card_product,card_product,card_powersetCard] at hbound
  exact hbound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)))

def multiplicity (K : ℕ) := (2:ℝ)^K * K.factorial

lemma multiplicity_pos (K : ℕ) : 0 < multiplicity K := by
  have := Nat.factorial_pos K
  unfold multiplicity; positivity

theorem many_vectors (h : FewBans Y b K) (hY : 0 < Y.card) (hK : n+1 ≤ K)
    (P : Vector n → Prop)
    (hm : ∀ S ∈ layouts Y b K, ∃ U ⊆ S, ∃ hU : U.card = n+1, P (gaps hU)) :
    ∃ G : Finset (Vector n),
      (Y.card:ℝ)^n ≤ multiplicity K * G.card ∧ ∀ g ∈ G, P g := by
  have hf : ∀ S ∈ layouts Y b K, ∃ U ⊆ S, U.card = n+1 ∧ P (code n U).2 := by
    intro S hS
    obtain ⟨U,hs,hu,hp⟩ := hm S hS
    exact ⟨U,hs,hu,by simpa [code,hu] using hp⟩
  choose! U hs hc hp using hf
  let G := (layouts Y b K).image (fun S => (code n (U S)).2)
  refine ⟨G,?_,?_⟩
  · have hb := pack_bound U hs hc
    have hb' : ((layouts Y b K).card:ℝ) ≤ (G.card:ℝ) * (Y.card * (Y.card:ℝ)^(K-(n+1))) :=
      by exact_mod_cast hb
    have hy' : 0 < (Y.card:ℝ) := by exact_mod_cast hY
    apply le_of_mul_le_mul_right _ (show 0 < (Y.card:ℝ)*Y.card^(K-(n+1)) by positivity)
    calc
      _ = (Y.card:ℝ)^K := by
        rw [←mul_assoc,←pow_succ,←pow_add,Nat.add_sub_of_le hK]
      _ ≤ multiplicity K * (layouts Y b K).card := h.count
      _ ≤ _ := by
        rw [mul_assoc (multiplicity K) (G.card:ℝ)]
        exact mul_le_mul_of_nonneg_left hb' (multiplicity_pos _).le
  intro g hg
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hg
  exact hp S hS

end
end Goldbach.Strings
