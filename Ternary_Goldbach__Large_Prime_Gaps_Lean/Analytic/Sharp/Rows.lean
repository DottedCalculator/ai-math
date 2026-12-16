import Analytic.Sharp.Trim
import Analytic.Triple.Step

/-! # Marked edges after truncation -/
namespace Goldbach.Sharp
open Real Finset Weights Triple
noncomputable section
open Classical

variable {D : Design} {X Z V δ U R M C : ℝ} {p d A v t K N q : ℕ} {S : Finset ℕ}
  {σ : Side} {L : Line}

def capAt (p : ℕ) (x : ℝ) (v : ℕ) (f : Signal) : Signal :=
  fun i => min (f i) (trimLevel p x / ((32*v:ℕ):ℝ))

def trimmed (p : ℕ) (W : Window D X Z V d A v S σ L) (R : ℝ) : Finset Label :=
  (W.labels R).image (fun t => (t.1,capAt p D.x v t.2))

theorem arbitrary_family (W : Window D X Z V d A v S σ L)
    (h : Trim D X V Z δ U v p) (hc : Arithmetic C) (ht : 4 ≤ t) (htv : (t:ℝ) ≤ V)
    (hS : S.card ≤ K+1) (hd : Strings.Apart S R) (hr : R < A)
    (strong : Graph → Prop)
    (lift : ∀ P : Graph, (∀ T ⊆ S, T.card = 2*D.k → ∃ e ∈ edges T, P e.1 e.2) →
      strong (fun i j => P (d*i) (d*j))) :
    Triple.Family (trimmed p W R) (2*D.k) K t d v C (trimLevel p D.x) U R L σ strong := by
  have hv := W.dom.pos
  have ht' : 0 < trimLevel p D.x := exp_pos _
  refine ⟨card_image_le.trans (W.size_labels hS R),?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨⟨e,f⟩,hf,rfl⟩ := mem_image.mp hy
    obtain ⟨T,hT,_,rfl⟩ := (W.mem_labels e f).mp hf
    let Y := W.chooseRow T hT
    apply (Y.envelope h.room).restrict hc _ ht htv
    intro i _
    have hm := Y.dominated R e i
    exact ⟨le_min hm.1 (by positivity),(min_le_left _ _).trans hm.2⟩
  · intro y hy i _
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact min_le_right _ _
  · intro y hy i hi
    obtain ⟨⟨e,f⟩,hf,rfl⟩ := mem_image.mp hy
    obtain ⟨T,hT,_,rfl⟩ := (W.mem_labels e f).mp hf
    exact (W.chooseRow T hT).supports e i (hi.trans_le (min_le_left _ _))
  intro B hB hb hcost x hx
  refine lift (fun i j => ∃ f : Signal, ((i,j),f) ∈ trimmed p W R ∧
    threshold (2*D.k) ≤ ((32*v:ℕ):ℝ)*smooth (32*v) B f x) ?_
  intro T hT hcard
  obtain ⟨T',hsub,hsize⟩ := exists_subset_card_eq (show D.k ≤ T.card by omega)
  have hmem := mem_powersetCard.mpr ⟨hsub.trans hT,hsize⟩
  let Y := W.chooseRow T' hmem
  obtain ⟨⟨a,b⟩,he,hm⟩ := clip_mark Y h hd hr hB hb hcost hx
  let f := Y.signal R (a,b)
  have h₁ : ((a,b),f) ∈ W.labels R := (W.mem_labels ..).mpr ⟨T',hmem,he,rfl⟩
  have h₂ : ((a,b),capAt p D.x v f) ∈ trimmed p W R := mem_image_of_mem _ h₁
  have h₃ : threshold (2*D.k) ≤ ((32*v:ℕ):ℝ)*smooth (32*v) B (capAt p D.x v f) x := by
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply smooth_mono hB hx
    exact fun i _ => le_min (clipped_le Y _ i).2 (clipped_cap Y _ _ _ _)
  exact ⟨_,edges_mono hsub he,_,h₂,h₃⟩

theorem trimmed_family (W : Window D X Z V d A v (positions d K) σ L)
    (h : Trim D X V Z δ U v p) (hc : Arithmetic C) (ht : 4 ≤ t) (htv : (t:ℝ) ≤ V)
    (hd0 : 0 < d) (hd : d ≤ A) (hr : R < d) :
    Triple.Family (trimmed p W R) (2*D.k) K t d v C (trimLevel p D.x) U R L σ := by
  apply arbitrary_family W h hc ht htv (positions_card hd0 K).le (spaced W.frame hr)
    (hr.trans_le (Nat.cast_le.mpr hd))
  intro P hP T hT hcard
  let T' := T.image (d * ·)
  have hs : T' ⊆ positions d K := image_mono _ (show T ⊆ range (K+1) from
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (hT _ hi)))
  have hsize : T'.card = 2*D.k :=
    (card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel hd0)).trans hcard
  obtain ⟨⟨a,b⟩,he,hp⟩ := hP T' hs hsize
  obtain ⟨ha,hb',hab⟩ := mem_edges.mp he
  change a ∈ T' at ha
  change b ∈ T' at hb'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
  exact ⟨i,hi,j,hj,Nat.lt_of_mul_lt_mul_left hab,hp⟩

theorem choose (S : Step K d A) (hK : 2 ≤ K) (H : Setup D X Z V q) (ha : (A:ℝ) ≤ Goldbach.H X)
    (hd : A ∣ q) (hAQ : A ≤ q) (hap : APAt X) (ht : Target X N)
    (hclasses : Classes N A q D.h (positions d K)) (hsize : Dimensions X A q v)
    (hroom : Trim D X V Z δ U v p) (had : Admits (2*D.k) K t C U)
    (hsel : Selects (2*D.k) K) (hV : (t:ℝ) ≤ V) (hM : 0 < M)
    (hgain : 2*M*trimLevel p D.x ^3 ≤ signalBound (2*D.k) K * ((32*v:ℕ):ℝ)) (hr : R < d) :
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
  have rows : Triple.Rows (trimmed p F R) (trimmed p G R) (trimmed p J R) (2*D.k) K t d v C (trimLevel p D.x) U R P Q L :=
    ⟨trimmed_family F hroom had.arith had.lower hV S.pos hda hr,
      trimmed_family G hroom had.arith had.lower hV S.pos hda hr,
      trimmed_family J hroom had.arith had.lower hV S.pos hda hr,
      hsel,hsize.nonempty,by have := H.kpos; omega⟩
  obtain ⟨i,j,z,hij,hw⟩ := rows.extract had (exp_pos _) hM hgain
  have hpos := Nat.sub_pos_of_lt hij.lt
  have hle := (Nat.sub_le j i).trans hij.upper
  have hg := S.divisible _ hpos hle
  exact ⟨d*(j-i),dvd_mul_right ..,Nat.le_mul_of_pos_right _ hpos,
    (Nat.mul_le_mul_left _ hle).trans S.size,hg,tracks.triples hij S.size hg hw⟩

end
end Goldbach.Sharp
