import Goldbach.Assembly
import Goldbach.Scales

/-! # Consequences stated directly for odd integers

In Theorem 1 there are two nested counts, with a single lower bound
function. This file multiplies those counts and specializes X to N.
-/
namespace Goldbach
open Filter Finset Real
noncomputable section

lemma Many.flatten {α β : Type*} {B : ℝ} {P : α → β → Prop}
    (h : Many B (fun x => Many B (P x))) (hb : 0 ≤ B) :
    Many (B*B) (fun p : α × β => P p.1 p.2) := by
  classical
  obtain ⟨T,ht,hw⟩ := h
  unfold Many at hw
  choose! S hS hs using hw
  let f (x : α) := (S x).image (Prod.mk x)
  have hf (x : α) : (f x).card = (S x).card :=
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  have hd : Set.PairwiseDisjoint (T: Set α) f := by
    intro a _ b _ hab
    refine disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨y,_,hy⟩ := mem_image.mp hp
    obtain ⟨z,_,hz⟩ := mem_image.mp hp'
    exact hab (Prod.mk.inj (hy.trans hz.symm)).1
  refine ⟨T.biUnion f,?_,?_⟩
  · rw [card_biUnion hd,Nat.cast_sum]
    calc
      _ ≤ (T.card:ℝ)*B := mul_le_mul_of_nonneg_right ht hb
      _ = ∑ _x ∈ T, B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun x hx => by rw [hf]; exact hS x hx
  intro p hp
  obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  exact hs x hx y hy

variable {N g p q r : ℕ} {c C X : ℝ}

theorem Witness.all_one (h : Witness X c N g p q r) (hn : N ≡ 3 [MOD g]) :
    ∀ t ∈ [p,p+g,q,q+g,r], t ≡ 1 [MOD g] := by
  have ht : 2 ≤ N := by have := h.gapP.left.two_le; have := h.sum_left; omega
  have hn' : N-2 ≡ 1 [MOD g] := by
    apply Nat.ModEq.add_left_cancel' 2
    rw [Nat.add_sub_of_le ht]; exact hn
  have hc : g.Coprime (N-2) := Nat.Coprime.symm (hn'.gcd_eq.trans (Nat.gcd_one_left _))
  have hp := (symmetric_iff_modEq h.gapP.left.one_le).mp h.symmP
  have hq := (symmetric_iff_modEq h.gapQ.left.one_le).mp (h.symmQ hc)
  have hr := (third_residue h.sum_left hp hq).symm.trans hn'
  intro t hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl
  · exact hp
  · exact Nat.add_modulus_modEq_iff.mpr hp
  · exact hq
  · exact Nat.add_modulus_modEq_iff.mpr hq
  · exact hr

lemma gap_shorter (hC : 0 < C) : ∀ᶠ X : ℝ in atTop, C * H X < X/10 := by
  filter_upwards [H_sublinear.bound (show 0 < 1/(20*C) by positivity),
    eventually_gt_atTop (0:ℝ)] with X hh hx
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos hx,one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at hh
  nlinarith [le_abs_self (H X)]

lemma nearLinear_square {B : ℝ → ℝ} (hb : NearLinear B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 0 < B X ∧ X^(2-ε) ≤ B X * B X := by
  filter_upwards [hb (ε/2) (by positivity),eventually_gt_atTop (0:ℝ)] with X hx h
  have hp := (Real.rpow_pos_of_pos h _).trans_le hx
  refine ⟨hp,?_⟩
  rw [show 2 - ε = 1-ε/2 + (1-ε/2) by ring, Real.rpow_add h]
  exact mul_le_mul hx hx (by positivity) hp.le

/-- A direct version of the main pair result in the abstract. -/
def AbstractCount : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, Odd N → ∃ G : Finset ℕ, Lengths N c C G ∧
      ∀ g ∈ G, ∃ S : Finset (ℕ × ℕ × ℕ), (N:ℝ)^(2-ε) ≤ S.card ∧
        ∀ t ∈ S, let (p,q,r) := t;
          Witness N c N g p q r ∧ g ∣ q^2 - 1 ∧ Signs N g q ∧
          (Symmetric q g ↔ g.Coprime (N-2)) ∧
          (N ≡ 3 [MOD g] → ∀ u ∈ [p,p+g,q,q+g,r], u ≡ 1 [MOD g])

theorem count_of_theorem1 (h : Theorem1ii) : AbstractCount := by
  obtain ⟨c,C,B,hc,hC,hB,ht⟩ := h
  -- Destructure the uniform lower-bound function before choosing ε.
  refine ⟨c,C,hc,hC,?_⟩
  intro ε he
  have ev := (ht.and ((nearLinear_square hB he).and (gap_shorter hC)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ev] with N hn hodd
  obtain ⟨h,⟨hb,hs⟩,hshort⟩ := hn
  obtain ⟨G,hG,hg⟩ := h N ⟨hodd,le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) N]⟩
  refine ⟨G,hG,?_⟩
  intro g hm
  have hh := hg g hm
  unfold Representations at hh
  obtain ⟨S,hS,hv⟩ := Many.flatten hh hb.le
  refine ⟨S,hs.trans hS,?_⟩
  rintro ⟨p,q,r⟩ hp
  obtain ⟨hw,hq,hσ⟩ := hv _ hp
  have hgr : g < r := Nat.cast_lt (α:=ℝ) |>.mp
    (((hG.scale g hm).2.trans_lt hshort).trans_le (hw.size r (by simp)).1)
  exact ⟨hw,hq,hσ,hw.second_symmetry_iff hgr,hw.all_one⟩

/-- An existence-only check whose conclusion uses no local definitions. -/
theorem odd_of_theorem1 (h : Theorem1ii) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ g p q r : ℕ, 0 < g ∧ Even g ∧ N = (p+g)+q+r ∧ N = p+(q+g)+r ∧
        p.Prime ∧ (p+g).Prime ∧ q.Prime ∧ (q+g).Prime ∧ r.Prime ∧
        [p,p+g,q,q+g,r].Nodup ∧
        (∀ n : ℕ, p < n → n < p+g → ¬n.Prime) ∧
        (∀ n : ℕ, q < n → n < q+g → ¬n.Prime) ∧
        g ∣ p-1 ∧ g ∣ q^2-1 ∧ (g ∣ q-1 ↔ g.Coprime (N-2)) := by
  obtain ⟨c,C,hc,hC,he⟩ := count_of_theorem1 h
  apply eventually_atTop.mp
  filter_upwards [he 1 zero_lt_one,
    tendsto_natCast_atTop_atTop.eventually (tendsto_H.eventually (eventually_gt_atTop 0)),
    eventually_gt_atTop (0:ℕ)] with N h ht hn ho
  obtain ⟨G,hG,hg⟩ := h ho
  have hpos : 0 < (G.card:ℝ) := (mul_pos hc ht).trans_le hG.count
  obtain ⟨g,hgm⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨S,hS,hs⟩ := hg g hgm
  have hspos : 0 < (S.card:ℝ) := (rpow_pos_of_pos (by positivity) _).trans_le hS
  obtain ⟨⟨p,q,r⟩,ht⟩ := card_pos.mp (Nat.cast_pos.mp hspos)
  obtain ⟨w,hd,_,he,_⟩ := hs _ ht
  exact ⟨g,p,q,r,w.gapP.pos,hG.even _ hgm,w.sum_left,w.sum_right,
    w.gapP.left,w.gapP.right,w.gapQ.left,w.gapQ.right,w.primeR,w.distinct,
    w.gapP.empty,w.gapQ.empty,w.symmP,hd,he⟩

end
end Goldbach
