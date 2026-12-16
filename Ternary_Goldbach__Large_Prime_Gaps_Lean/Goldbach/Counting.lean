import Goldbach.Selection
import Goldbach.Scales

/-!
# Counting distinct lengths

For a fixed B we supply one successful width g for every dilation B*j.
A fixed g has at most B preimages because the quotient g/(B*j) determines j.
The lower and upper ends of the interval of j are chosen independently of
the target. This proves the positive proportion assertion, not just
infinitely many lengths or one length per X.
-/
namespace Goldbach
open Finset Filter
noncomputable section

lemma count_dilates {B : ℕ} (hB : 0 < B) (T : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ j ∈ T, 0 < j ∧ B*j ∣ f j ∧ B*j ≤ f j ∧ f j ≤ B*j*B) :
    T.card ≤ (T.image f).card * B := by
  let q := fun j => f j / (B*j)
  have hq : ∀ j ∈ T, 0 < q j ∧ q j ≤ B ∧ q j * (B*j) = f j := by
    intro j hj
    obtain ⟨hj,hd,hl,hu⟩ := h _ hj
    have hbj := Nat.mul_pos hB hj
    have eq : q j * (B*j) = f j := Nat.div_mul_cancel hd
    refine ⟨?_,?_,eq⟩
    · by_contra! hzero
      rw [← eq, Nat.eq_zero_of_le_zero hzero, zero_mul] at hl
      omega
    · apply le_of_mul_le_mul_right _ hbj
      rw [eq,mul_comm B (B*j)]
      exact hu
  have hinj : Set.InjOn (fun j => (f j,q j)) T := by
    intro i hi j hj he
    have ⟨he₁,he₂⟩ := Prod.mk.inj he
    have hmul := (hq _ hi).2.2.trans (he₁.trans (hq _ hj).2.2.symm)
    rw [he₂] at hmul
    exact Nat.mul_left_cancel hB (Nat.mul_left_cancel (hq _ hj).1 hmul)
  have hc : T.card ≤ ((T.image f) ×ˢ Icc 1 B).card := by
    apply card_le_card_of_injOn _ _ hinj
    intro i hi
    exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_Icc.mpr ⟨(hq i hi).1,(hq i hi).2.1⟩⟩
  simpa [Nat.card_Icc] using hc

/-- Uniform range of scales for one fixed template. -/
structure Dilation (X τ c : ℝ) (B n : ℕ) : Prop where
  large : 0 < n
  size : c * H X * B ≤ (n : ℝ)
  lower : τ * H X / (4 * (B:ℝ)^2) ≤ (n : ℝ)
  upper : ((B * (2*n) * B : ℕ) : ℝ) ≤ τ * H X

lemma dilations {B : ℕ} (hB : 0 < B) {τ c : ℝ} (hτ : 0 < τ)
    (hc : c ≤ τ / (4 * (B:ℝ)^2) / B) :
    ∀ᶠ X : ℝ in atTop, ∃ n, Dilation X τ c B n := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  filter_upwards [tendsto_H.eventually (eventually_ge_atTop (4 * (B:ℝ)^2 / τ)),
    tendsto_H.eventually (eventually_gt_atTop 0)] with X hX hH
  let v := τ * H X / (2 * (B:ℝ)^2)
  have hv : 2 ≤ v := by
    unfold v
    rw [le_div_iff₀ (by positivity)]
    have := (div_le_iff₀ hτ).mp hX
    linarith
  have hlo : τ * H X / (4 * (B:ℝ)^2) ≤ (⌊v⌋₊:ℝ) := by
    have he : τ * H X / (4 * (B:ℝ)^2) = v/2 := by unfold v; ring
    rw [he]
    linarith [Nat.lt_floor_add_one v]
  refine ⟨⌊v⌋₊,Nat.floor_pos.mpr (by linarith),?_,hlo,?_⟩
  · apply le_trans _ hlo
    calc
      _ ≤ τ / (4 * (B:ℝ)^2) / B * H X * B := by gcongr
      _ = _ := by field_simp
  · have hu := (le_div_iff₀ (by positivity : 0 < 2 * (B:ℝ)^2)).mp
      (show (⌊v⌋₊:ℝ) ≤ τ * H X / (2 * (B:ℝ)^2) from Nat.floor_le (by linarith : 0 ≤ v))
    push_cast
    linarith

theorem count_lengths {X τ c : ℝ} {B n : ℕ} (hB : 0 < B)
    (hH : 0 ≤ H X) (hτ : τ ≤ 1) (hc : 0 < c) (A : Dilation X τ c B n)
    (P : ℕ → Prop)
    (h : ∀ j ∈ Icc n (2*n), ∃ g : ℕ, B*j ∣ g ∧ B*j ≤ g ∧ g ≤ B*j*B ∧ Even g ∧ P g) :
    ∃ G : Finset ℕ, Lengths X c 1 G ∧ ∀ g ∈ G, P g := by
  classical
  choose! f hf using h
  let T := Icc n (2*n)
  let G := T.image f
  have hpre : T.card ≤ G.card * B := by
    apply count_dilates hB
    intro j hj
    obtain ⟨hd,hl,hu,_⟩ := hf j hj
    exact ⟨A.large.trans_le (mem_Icc.mp hj).1,hd,hl,hu⟩
  have hcount : c * H X ≤ (G.card : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (B : ℝ) by positivity)
    apply A.size.trans
    have hn : n ≤ T.card := by unfold T; rw [Nat.card_Icc]; omega
    exact_mod_cast hn.trans hpre
  refine ⟨G,⟨hcount,?_,?_⟩,?_⟩
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    exact (hf _ hj).2.2.2.1
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    obtain ⟨_,hl,hu,_⟩ := hf j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have hlow := hj₁.trans ((Nat.le_mul_of_pos_left j hB).trans hl)
    have hupp := hu.trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_left B hj₂))
    constructor
    · have hb : 1 ≤ (B : ℝ) := by exact_mod_cast hB
      exact (le_mul_of_one_le_right (by positivity) hb).trans
        (A.size.trans (Nat.cast_le.mpr hlow))
    · exact (Nat.cast_le.mpr hupp).trans (A.upper.trans (mul_le_mul_of_nonneg_right hτ hH))
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    exact (hf _ hj).2.2.2.2

end
end Goldbach
