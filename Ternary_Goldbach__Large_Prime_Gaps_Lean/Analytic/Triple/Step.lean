import Analytic.Triple.Lines

/-! # One dilation of the three rows -/
namespace Goldbach.Triple
open Real Finset Weights
noncomputable section

structure Step (K d A : ℕ) : Prop where
  pos : 0 < d
  multiple : d ∣ A
  size : d*K ≤ A
  divisible : ∀ j : ℕ, 0 < j → j ≤ K → d*j ∣ A
  primes : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ d

variable {D : Design} {X Z V C M R U δ : ℝ} {N A q v K d t : ℕ}

namespace Step
variable (S : Step K d A)
include S

lemma point {x : ℕ} (hx : x ∈ positions d K) : x ≤ A ∧ d ∣ x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨(Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hi))).trans S.size,
    dvd_mul_right ..⟩

lemma allowed {p x : ℕ} (hp : p.Prime) (ha : p ∣ A) (hx : x ∈ positions d K) :
    p ∣ x := (S.primes p hp ha).trans (S.point hx).2

lemma frame (hd : A ∣ q) : RowFrame (positions d K) d A q := by
  refine ⟨fun _ h => (S.point h).1,fun _ h => (S.point h).2,?_⟩
  rintro ⟨a,b⟩ he p _ hh
  obtain ⟨ha,hb,hab⟩ := mem_edges.mp he
  change a ∈ positions d K at ha
  change b ∈ positions d K at hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have hij := Nat.lt_of_mul_lt_mul_left (show d*i < d*j from hab)
  have hg := S.divisible (j-i) (by omega)
    ((Nat.sub_le j i).trans (Nat.le_of_lt_succ (mem_range.mp hj)))
  apply hh.trans
  change d*j-d*i ∣ q
  rw [←Nat.mul_sub]
  exact hg.trans hd

lemma choose (hK : 2 ≤ K) (H : Setup D X Z V q) (ha : (A:ℝ) ≤ Goldbach.H X)
    (hd : A ∣ q) (hAQ : A ≤ q) (hap : APAt X) (ht : Target X N)
    (hclasses : Classes N A q D.h (positions d K)) (hsize : Dimensions X A q v)
    (hroom : Room D X Z V v δ U) (had : Admits D.k K t C U)
    (hsel : Selects D.k K) (hV : (t:ℝ) ≤ V) (hM : 0 < M)
    (hgain : 2*M*V^3 ≤ signalBound D.k K * ((32*v:ℕ):ℝ)) (hr : R < d) :
    ∃ g : ℕ, d ∣ g ∧ d ≤ g ∧ g ≤ A ∧ g ∣ A ∧
      Triples X R M N g (fun _ _ _ => True) := by
  obtain ⟨a,b,c,h₁,h₂,h₃,tracks⟩ := hsize.tracks ht hd hclasses
  let P : Line := ⟨a,q,H.qpos⟩
  let Q : Line := ⟨b,q,H.qpos⟩
  let L : Line := ⟨c,q,H.qpos⟩
  let Y := positions d K
  have ha₁ : Base D X Z V d A v Y .first P :=
    ⟨H,S.frame hd,hap,tracks.left,hAQ,ha,h₁.1,h₁.2⟩
  have ha₂ : Base D X Z V d A v Y .second Q :=
    ⟨H,S.frame hd,hap,tracks.middle,hAQ,ha,h₂.1,h₂.2⟩
  have ha₃ : Base D X Z V d A v Y .first L :=
    ⟨H,S.frame hd,hap,tracks.right,hAQ,ha,h₃.1,h₃.2⟩
  obtain ⟨F⟩ := ha₁.window
  obtain ⟨G⟩ := ha₂.window
  obtain ⟨J⟩ := ha₃.window
  have hda : d ≤ A := (Nat.le_mul_of_pos_right _ (show 0 < K by omega)).trans S.size
  have rows : Rows (F.labels R) (G.labels R) (J.labels R) D.k K t d v C V U R P Q L :=
    ⟨family F hroom had.arith had.lower hV S.pos hda hr,
      family G hroom had.arith had.lower hV S.pos hda hr,
      family J hroom had.arith had.lower hV S.pos hda hr,
      hsel,hsize.nonempty,by have := H.kpos; omega⟩
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by have := had.lower; omega)
  obtain ⟨i,j,z,hij,hw⟩ := rows.extract had (ht0.trans_le hV) hM hgain
  have hpos := Nat.sub_pos_of_lt hij.lt
  have hle := (Nat.sub_le j i).trans hij.upper
  have hg := S.divisible _ hpos hle
  exact ⟨d*(j-i),dvd_mul_right ..,Nat.le_mul_of_pos_right _ hpos,
    (Nat.mul_le_mul_left _ hle).trans S.size,hg,tracks.triples hij S.size hg hw⟩

end Step
end
end Goldbach.Triple
