import Analytic.Triple.Family

/-! # A lower bound for the sum over aligned triples of edges -/
namespace Goldbach.Triple
open Finset Real
noncomputable section
open Classical

abbrev Item := Label × Label × Label

abbrev Relation3 := ℕ → ℕ → ℕ → Prop

structure Aligned (fits : Relation3) (d : ℕ) (p : Item) : Prop where
  witness : ∃ i j z, fits i j z ∧
    p.1.1 = (d*i,d*j) ∧ p.2.1.1 = (d*(z+i),d*(z+j)) ∧ p.2.2.1 = (d*z,d*(z+(j-i)))

def aligned (fits : Relation3) (d : ℕ) (F G H : Finset Label) := (F ×ˢ (G ×ˢ H)).filter (Aligned fits d)

def eval (B : Finset ℕ) (v : ℕ) (p : Item) (x y z : ℕ) :=
  if x+y+z ≡ 11*v [MOD 32*v] then
    smooth (32*v) B p.1.2 x * smooth (32*v) B p.2.1.2 y * smooth (32*v) B p.2.2.2 z
  else 0

def tally (B : Finset ℕ) (v : ℕ) (p : Item) :=
  count (32*v) (11*v) (smooth (32*v) B p.1.2)
    (smooth (32*v) B p.2.1.2) (smooth (32*v) B p.2.2.2)

def signalBound (k K : ℕ) := threshold k ^ 3 / (2048 * (nLabels K:ℝ)^3)

lemma nLabels_pos (K : ℕ) : 0 < nLabels K := by unfold nLabels; positivity

lemma signalBound_pos {k : ℕ} (hk : 0 < k) (K : ℕ) : 0 < signalBound k K := by
  have := nLabels_pos K
  unfold signalBound threshold; positivity

variable {F G H : Finset Label} {k K t d v : ℕ} {C V U R : ℝ} {L P Q : Line}
  {B : Finset ℕ} {strong : Graph → Prop} {fits : Relation3}

lemma mem_aligned {p : Item} :
    p ∈ aligned fits d F G H ↔ (p.1 ∈ F ∧ p.2.1 ∈ G ∧ p.2.2 ∈ H) ∧ Aligned fits d p := by
  simp [aligned]

structure Rows (F G H : Finset Label) (k K t d v : ℕ) (C V U R : ℝ)
    (L P Q : Line) (strong : Graph → Prop := fun P => Dense P k K)
    (fits : Relation3 := Alignment K) : Prop where
  left : Family F k K t d v C V U R L .first strong
  middle : Family G k K t d v C V U R P .second strong
  right : Family H k K t d v C V U R Q .first strong
  select : ∀ M N T : Graph, strong M → strong N → strong T →
    ∃ i j z, fits i j z ∧ M i j ∧ N (z+i) (z+j) ∧ T z (z+(j-i))
  vpos : 0 < v
  kpos : 0 < k

namespace Rows
variable (A : Rows F G H k K t d v C V U R L P Q strong fits)
include A

lemma card : (aligned fits d F G H).card ≤ (nLabels K)^3 := by
  apply (card_filter_le ..).trans
  rw [card_product,card_product]
  exact (Nat.mul_le_mul A.left.size (Nat.mul_le_mul A.middle.size A.right.size)).trans_eq
    (by ring)

lemma nn {p : Item} (hp : p ∈ aligned fits d F G H) (B : Finset ℕ) (x y z : ℕ) :
    0 ≤ eval B v p x y z := by
  obtain ⟨hf,hg,hh⟩ := (mem_aligned.mp hp).1
  have hv := A.vpos
  unfold eval
  split
  · exact mul_nonneg (mul_nonneg
      (smooth_nn (by positivity) B (A.left.fourier _ hf).nn x)
      (smooth_nn (by positivity) B (A.middle.fourier _ hg).nn y))
      (smooth_nn (by positivity) B (A.right.fourier _ hh).nn z)
  exact le_rfl

lemma point (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    {x y : ℕ} (hx : x ∈ Ico (3*v) (4*v)) (hy : y ∈ Ico (3*v) (4*v)) :
    (threshold k / ((32*v:ℕ):ℝ))^3 ≤
      ∑ z ∈ range (32*v), ∑ p ∈ aligned fits d F G H, eval B v p x y z := by
  let z := 11*v-x-y
  have hv := A.vpos
  simp only [mem_Ico] at hx hy
  have hx' : x ∈ Icc (2*v) (6*v) := mem_Icc.mpr (by omega)
  have hy' : y ∈ Icc (2*v) (6*v) := mem_Icc.mpr (by omega)
  have hz' : z ∈ Icc (2*v) (6*v) := mem_Icc.mpr (by unfold z; omega)
  obtain ⟨a,b,u,ha,⟨f,hf,hf'⟩,⟨g,hg,hg'⟩,⟨h,hh,hh'⟩⟩ := A.select _ _ _
    (A.left.dense B hB hb hcost x hx') (A.middle.dense B hB hb hcost y hy')
    (A.right.dense B hB hb hcost z hz')
  let p : Item := (((d*a,d*b),f),((d*(u+a),d*(u+b)),g),((d*u,d*(u+(b-a))),h))
  have hp : p ∈ aligned fits d F G H :=
    mem_aligned.mpr ⟨⟨hf,hg,hh⟩,⟨a,b,u,ha,rfl,rfl,rfl⟩⟩
  have hz : z ∈ range (32*v) := mem_range.mpr (by unfold z; omega)
  apply le_trans _ (single_le_sum
    (f:=fun z => ∑ p ∈ aligned fits d F G H, eval B v p x y z)
    (fun z _ => sum_nonneg fun _ h => A.nn h B x y z) hz)
  apply le_trans _ (single_le_sum (f:=fun p => eval B v p x y z)
    (fun _ h => A.nn h B x y z) hp)
  have he : x+y+z = 11*v := by unfold z; omega
  rw [eval,ite_eq_left (show x+y+z ≡ 11*v [MOD 32*v] by rw [he])]
  let m := ((32*v:ℕ):ℝ)
  have hm : 0 < m := by unfold m; positivity
  have h₀ : 0 ≤ threshold k/m := by unfold threshold; positivity
  have aux (a : ℝ) (h : threshold k ≤ m*a) : threshold k/m ≤ a :=
    (div_le_iff₀ hm).mpr (by rwa [mul_comm])
  change (threshold k/m)^3 ≤ smooth (32*v) B f x * smooth (32*v) B g y * smooth (32*v) B h z
  rw [pow_succ,sq]
  exact mul_le_mul (mul_le_mul (aux _ hf') (aux _ hg') h₀ (h₀.trans (aux _ hf')))
    (aux _ hh') h₀ (mul_nonneg (h₀.trans (aux _ hf')) (h₀.trans (aux _ hg')))

lemma total (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U) :
    (v:ℝ)^2 * (threshold k/((32*v:ℕ):ℝ))^3 ≤
      ∑ p ∈ aligned fits d F G H, tally B v p := by
  let T := Ico (3*v) (4*v)
  have hc : T.card = v := by rw [show T = _ from rfl,Nat.card_Ico]; omega
  have hs : T ⊆ range (32*v) := fun _ h =>
    mem_range.mpr (by have := (mem_Ico.mp h).2; omega)
  let Z := fun x y => ∑ z ∈ range (32*v), ∑ p ∈ aligned fits d F G H, eval B v p x y z
  have hn (x y : ℕ) : 0 ≤ Z x y :=
    sum_nonneg fun z _ => sum_nonneg fun _ h => A.nn h B x y z
  calc
    _ = ∑ _x ∈ T, ∑ _y ∈ T, (threshold k/((32*v:ℕ):ℝ))^3 := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc]; ring
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, Z x y := sum_le_sum fun _ hx =>
      sum_le_sum fun _ hy => A.point hB hb hcost hx hy
    _ ≤ ∑ x ∈ range (32*v), ∑ y ∈ range (32*v), Z x y := by
      apply le_trans (b:=∑ x ∈ T, ∑ y ∈ range (32*v), Z x y)
      · exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hn ..)
      exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sum_nonneg fun _ _ => hn ..)
    _ = _ := by
      unfold Z
      simp_rw [sum_comm (s:=range (32*v)) (t:=aligned fits d F G H)]
      rfl

lemma positive (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U) :
    ∃ p ∈ aligned fits d F G H, 2 * signalBound k K ≤ ((32*v:ℕ):ℝ) * tally B v p := by
  have hv := A.vpos
  have ht : 0 < threshold k := by have := A.kpos; unfold threshold; positivity
  have hl := A.total hB hb hcost
  let E := aligned fits d F G H
  have he : E.Nonempty := by
    by_contra he
    change _ ≤ ∑ p ∈ E, tally B v p at hl
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hl
    exact hl.not_gt (by positivity)
  obtain ⟨p,hp,hmax⟩ := exists_max_image E (tally B v) he
  have hf : 0 ≤ tally B v p := by
    unfold tally count
    apply sum_nonneg; intro x _
    apply sum_nonneg; intro y _
    exact sum_nonneg fun z _ => A.nn hp B x y z
  have hh := sum_le_card_nsmul E (tally B v) _ hmax
  rw [nsmul_eq_mul] at hh
  have hh' : (E.card:ℝ) ≤ (nLabels K:ℝ)^3 := by exact_mod_cast A.card
  have h₁ := (hl.trans hh).trans (mul_le_mul_of_nonneg_right hh' hf)
  have hn := nLabels_pos K
  refine ⟨p,hp,?_⟩
  unfold signalBound
  push_cast at h₁ ⊢
  field_simp at h₁ ⊢
  linarith only [h₁]

end Rows
end
end Goldbach.Triple
