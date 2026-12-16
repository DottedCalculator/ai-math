import Analytic.Triple.Mark
import Analytic.Triple.Transfer
import Goldbach.Triple.Graph

/-! # The finitely many pair-counting functions for one row -/
namespace Goldbach.Triple
open Finset Real Weights
noncomputable section
open Classical

abbrev Label := Edge × Signal
def positions (d K : ℕ) := (range (K+1)).image (d * ·)
def nLabels (K : ℕ) := 2^(K+1)*(K+1)^2

def existsPair (F : Finset Label) (k d v : ℕ) (B : Finset ℕ) (x : ℕ) : Graph :=
  fun i j => ∃ f : Signal, ((d*i,d*j),f) ∈ F ∧
    threshold k ≤ ((32*v:ℕ):ℝ) * smooth (32*v) B f x

structure Family (F : Finset Label) (k K t d v : ℕ) (C V U R : ℝ) (L : Line) (σ : Side)
    (strong : Graph → Prop := fun P => Dense P k K) : Prop where
  size : F.card ≤ nLabels K
  fourier : ∀ p ∈ F, Restricted (32*v) t C p.2
  cap : ∀ p ∈ F, ∀ x ∈ range (32*v), p.2 x ≤ V/((32*v:ℕ):ℝ)
  supports : ∀ p ∈ F, ∀ x, 0 < p.2 x → x ∈ Ioc 0 (8*v) ∧ marks σ R p.1 (L.val x)
  dense : ∀ B : Finset ℕ, B ⊆ Icc 1 v → 0 < B.card → ((32*v:ℕ):ℝ)/B.card ≤ U →
    ∀ x ∈ Icc (2*v) (6*v), strong (existsPair F k d v B x)

variable {D : Design} {X Z V δ U R C : ℝ} {v d A t K : ℕ} {S T : Finset ℕ}
  {σ : Side} {L : Line}

lemma positions_card (hd : 0 < d) (K : ℕ) : (positions d K).card = K+1 := by
  rw [positions,card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel hd),card_range]

lemma Choice.supports (W : Choice D X Z V d A v S T σ L) (e : Edge) (x : ℕ)
    (h : 0 < W.signal R e x) : x ∈ Ioc 0 (8*v) ∧ marks σ R e (L.val x) := by
  by_cases hx : x ∈ Ioc 0 (8*v)
  · refine ⟨hx,?_⟩
    by_contra hn
    simp [signal,slice,hx,ind,hn] at h
  simp [signal,slice,hx] at h

namespace Window
variable (W : Window D X Z V d A v S σ L)

def chooseRow (T : Finset ℕ) (ht : T ∈ S.powersetCard D.k) :
    Choice D X Z V d A v S T σ L :=
  ⟨W,(mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2⟩

def labels (R : ℝ) : Finset Label :=
  (S.powersetCard D.k).attach.biUnion fun u =>
    (edges u.val).image (fun e => (e,(W.chooseRow u.val u.property).signal R e))

lemma mem_labels (e : Edge) (f : Signal) :
    (e,f) ∈ W.labels R ↔ ∃ T : Finset ℕ, ∃ hT : T ∈ S.powersetCard D.k,
      e ∈ edges T ∧ f = (W.chooseRow T hT).signal R e := by
  rw [labels,mem_biUnion]
  constructor
  · rintro ⟨⟨T,hT⟩,_,h⟩
    obtain ⟨e',he,heq⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact ⟨T,hT,he,rfl⟩
  rintro ⟨T,hT,he,rfl⟩
  exact ⟨⟨T,hT⟩,mem_attach _ _,mem_image_of_mem _ he⟩

lemma size_labels (hS : S.card ≤ K+1) (R : ℝ) : (W.labels R).card ≤ nLabels K := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _ ∈ (S.powersetCard D.k).attach, (K+1)^2)
  · apply sum_le_sum
    intro t _
    apply card_image_le.trans
    apply (edges_card_le _).trans
    have h := card_le_card (mem_powersetCard.mp t.property).1
    exact Nat.pow_le_pow_left (h.trans hS) _
  rw [sum_const,smul_eq_mul,card_attach,nLabels]
  apply Nat.mul_le_mul_right
  have he : S.powersetCard D.k ⊆ S.powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  apply (card_le_card he).trans
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) hS

lemma marked (h : Room D X Z V v δ U) (hd : d ≤ A) (hr : R < d)
    (hT : T ⊆ S) (ht : T.card = D.k)
    {B : Finset ℕ} (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    {x : ℕ} (hx : x ∈ Icc (2*v) (6*v)) :
    ∃ e ∈ edges T, ∃ f : Signal, (e,f) ∈ W.labels R ∧
      threshold D.k ≤ ((32*v:ℕ):ℝ) * smooth (32*v) B f x := by
  have ht' := mem_powersetCard.mpr ⟨hT,ht⟩
  obtain ⟨e,he,hf⟩ := (W.chooseRow T ht').mark h (spaced W.frame hr)
    (hr.trans_le (Nat.cast_le.mpr hd)) hB hb hcost hx
  exact ⟨e,he,_,(W.mem_labels ..).mpr ⟨T,ht',he,rfl⟩,hf⟩

end Window

lemma family (W : Window D X Z V d A v (positions d K) σ L) (h : Room D X Z V v δ U)
    (hc : Arithmetic C) (ht : 4 ≤ t) (htv : (t:ℝ) ≤ V)
    (hd0 : 0 < d) (hd : d ≤ A) (hr : R < d) :
    Family (W.labels R) D.k K t d v C V U R L σ := by
  refine ⟨W.size_labels (positions_card hd0 K).le _,?_,?_,?_,?_⟩
  · rintro ⟨e,f⟩ hf
    obtain ⟨T,hT,_,rfl⟩ := (W.mem_labels e f).mp hf
    let Y := W.chooseRow T hT
    exact (Y.envelope h).restrict hc (fun i _ => Y.dominated R e i) ht htv
  · rintro ⟨e,f⟩ hf x hx
    obtain ⟨T,hT,_,rfl⟩ := (W.mem_labels e f).mp hf
    let Y := W.chooseRow T hT
    exact (Y.dominated R e x).2.trans ((Y.envelope h).cap _ hx)
  · rintro ⟨e,f⟩ hf x hx
    obtain ⟨T,hT,_,rfl⟩ := (W.mem_labels e f).mp hf
    exact (W.chooseRow T hT).supports e x hx
  intro B hB hb hcost x hx T hT hcard
  let T' := T.image (d * ·)
  have hs : T' ⊆ positions d K :=
    image_mono (d * ·) (show T ⊆ range (K+1) from fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hT i hi)))
  have ht' : T'.card = D.k := (card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel hd0)).trans hcard
  obtain ⟨⟨a,b⟩,he,hf⟩ := W.marked h hd hr hs ht' hB hb hcost hx
  obtain ⟨ha,hb,hab⟩ := mem_edges.mp he
  change a ∈ T' at ha
  change b ∈ T' at hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  exact ⟨i,hi,j,hj,Nat.lt_of_mul_lt_mul_left hab,hf⟩

end
end Goldbach.Triple
