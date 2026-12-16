import Goldbach.Strings.Block
import Goldbach.Weights.RowGeometry

/-! # Consecutive primes in the rows of a common arithmetic progression -/
namespace Goldbach.Triple
open Finset Weights
variable {σ : Side} {S T : Finset ℕ} {x d D Q : ℕ} {R : ℝ}

lemma spaced (F : RowFrame S d D Q) (hr : R < d) : Strings.Apart S R := by
  intro i hi j hj hne
  have hm : i ≡ j [MOD d] := (F.multiple i hi).modEq_zero_nat.trans
    (F.multiple j hj).modEq_zero_nat.symm
  exact hr.trans_le (distance_bound hne hm)

theorem clean_pair (F : RowFrame S d D Q) (hT : T ⊆ S) (hd : Strings.Apart S R) (hx : D ≤ x) (hr : R < D)
    (hclean : Clean σ x D T) (hp : 2 ≤ (primesAt σ x T).card) :
    ∃ e ∈ edges T, Pair (σ.base x e) (width e) R := by
  obtain ⟨a,ha,b,hb,hab,hmin⟩ := first_two hp
  obtain ⟨ha,hpa⟩ := mem_filter.mp ha
  obtain ⟨hb,hpb⟩ := mem_filter.mp hb
  have he : (a,b) ∈ edges T := mem_edges.mpr ⟨ha,hb,hab⟩
  have haD := F.bound _ (hT ha)
  have hbD := F.bound _ (hT hb)
  have hsep : Strings.Apart T R :=
    fun i hi j hj => hd _ (hT hi) _ (hT hj)
  have he' := hr
  have ia := Strings.isolated hclean hx (fun i hi => F.bound i (hT hi)) hsep he' ha
  have ib := Strings.isolated hclean hx (fun i hi => F.bound i (hT hi)) hsep he' hb
  have empty : ∀ s, σ.base x (a,b) < s → s < σ.base x (a,b) + width (a,b) → ¬Nat.Prime s := by
    intro s hs hs' ps
    have hw : inWindow x D s := by
      cases σ <;> simp only [inWindow,Side.base,width] at * <;> omega
    obtain ⟨i,hi,rfl⟩ := hclean _ hw ps
    have hiD := F.bound _ (hT hi)
    have hmid : a < i ∧ i < b := by
      cases σ <;> simp only [Side.base,Side.atPos,width] at hs hs' <;> omega
    exact hmid.2.not_ge (hmin i (mem_filter.mpr ⟨hi,ps⟩) hmid.1)
  refine ⟨(a,b),he,?_⟩
  cases σ with
  | first =>
    have eq : Side.first.base x (a,b) + width (a,b) = Side.first.atPos x b := by
      simp only [Side.base,Side.atPos,width]; omega
    exact ⟨⟨Frame.width_pos he,hpa,eq.symm ▸ hpb,empty⟩,ia,eq.symm ▸ ib⟩
  | second =>
    have eq : Side.second.base x (a,b) + width (a,b) = Side.second.atPos x a := by
      simp only [Side.base,Side.atPos,width]; omega
    exact ⟨⟨Frame.width_pos he,hpb,eq.symm ▸ hpa,empty⟩,ib,eq.symm ▸ ia⟩

lemma pointwise_mark (F : RowFrame S d D Q) (hT : T ⊆ S) (hd : Strings.Apart S R) (hr : R < D)
    {x : ℕ} (hx : D ≤ x) :
    ((primesAt σ x T).card:ℝ) ≤ 1 + ind (¬Clean σ x D T) * T.card +
       (∑ e ∈ edges T, ind (marks σ R e x)) * T.card := by
  have hnn : 0 ≤ ∑ e ∈ edges T, ind (marks σ R e x) :=
    sum_nonneg fun _ _ => ind_nonneg _
  have hc : ((primesAt σ x T).card:ℝ) ≤ T.card := by
    exact_mod_cast (card_filter_le T (fun i => Nat.Prime (σ.atPos x i)))
  have hn : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
  by_cases hbad : ¬Clean σ x D T
  · rw [ind, ite_eq_left hbad]
    linarith [mul_nonneg hnn hn]
  rw [ind,ite_eq_right hbad]
  by_cases hp : 2 ≤ (primesAt σ x T).card
  · obtain ⟨e,he,hh⟩ := clean_pair F hT hd hx hr (not_not.mp hbad) hp
    have h₁ : 1 ≤ ∑ i ∈ edges T, ind (marks σ R i x) := by
      refine le_trans ?_ (single_le_sum (f := fun i => ind (marks σ R i x))
        (fun _ _ => ind_nonneg _) he)
      rw [ind,ite_eq_left (show marks σ R e x from hh)]
    linarith [mul_le_mul_of_nonneg_right h₁ hn]
  have : ((primesAt σ x T).card:ℝ) ≤ 1 := by
    exact_mod_cast (show (primesAt σ x T).card ≤ 1 by omega)
  linarith [mul_nonneg hnn hn]

end Goldbach.Triple
