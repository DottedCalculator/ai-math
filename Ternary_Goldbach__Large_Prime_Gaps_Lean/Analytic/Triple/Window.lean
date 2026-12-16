import Analytic.Triple.Major
import Analytic.Triple.Local

/-! # A row of the three-pair construction

The index runs from 1 to 8v. The cyclic group has order 32v.
This choice leaves room to recover an integer sum from a congruence.
-/
namespace Goldbach.Triple
open Finset Real Weights _root_.Goldbach.Fourier
noncomputable section

structure Domain (X : ℝ) (A v : ℕ) (L : Line) : Prop where
  pos : 0 < v
  low : X/5 + 2*A ≤ L.A
  high : (L.val (8*v):ℝ) + 2*A ≤ X
  long : Long X L.Q 0 (8*v)

structure Base (D : Design) (X Z V : ℝ) (d A v : ℕ)
    (S : Finset ℕ) (σ : Side) (L : Line) : Prop where
  setup : Setup D X Z V L.Q
  frame : RowFrame S d A L.Q
  ap : APAt X
  dom : Domain X A v L
  AQ : A ≤ L.Q
  AH : (A:ℝ) ≤ H X
  sparse : Sparse A L.Q L.A D.h
  allowed : Allowed σ L.Q L.A S

structure Window (D : Design) (X Z V : ℝ) (d A v : ℕ)
    (S : Finset ℕ) (σ : Side) (L : Line) extends Base D X Z V d A v S σ L where
  r : Flag → ℕ
  roots : RootData D.P L (2*A) r

variable {D : Design} {X Z V : ℝ} {d A v : ℕ} {S T : Finset ℕ} {σ : Side} {L : Line}

lemma Base.window (h : Base D X Z V d A v S σ L) : Nonempty (Window D X Z V d A v S σ L) := by
  obtain ⟨r,hr⟩ := roots_exist (L:=L) D.env.primes h.setup.noQ (2*A)
  exact ⟨⟨h,r,hr⟩⟩

structure Choice (D : Design) (X Z V : ℝ) (d A v : ℕ)
    (S T : Finset ℕ) (σ : Side) (L : Line) extends Window D X Z V d A v S σ L where
  sub : T ⊆ S
  count : T.card = D.k

namespace Choice
variable (W : Choice D X Z V d A v S T σ L)

def I (_W : Choice D X Z V d A v S T σ L) := required σ A T
def J (_W : Choice D X Z V d A v S T σ L) := rejected σ L A T
def wt := D.weight W.I W.J W.r
def volume := D.normal W.I W.J
def coordinate (_W : Choice D X Z V d A v S T σ L) (i : ℕ) := atIndex L (2*A) i

lemma card : W.I.card = D.k :=
  (card_image_iff.mpr (index_inj σ W.frame W.sub)).trans W.count

include W in
lemma start_ok : 2*A ≤ L.A := Nat.cast_le (α:=ℝ) |>.mp
  (by push_cast; linarith [W.dom.low,W.setup.X_pos])

lemma small : W.J.card ≤ D.h := by
  have hx := W.start_ok
  have ha : 2*A ≤ L.val 0 := by simpa [Line.val] using hx
  apply (card_le_card (show W.J ⊆ sites L (2*A) from sdiff_subset)).trans
  apply le_trans _ (W.sparse L.A hx (Nat.ModEq.refl _))
  apply card_le_card_of_injOn (fun i => site L (2*A) i 0)
  · intro i hi
    have hu := width_sites hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,(site_units ha hu).mp hi⟩
    simp only [site,Line.val,mul_zero,add_zero]; omega
  intro i _ j _ he
  simp only [site,Line.val,mul_zero,add_zero] at he
  omega
lemma disj : Disjoint W.I W.J := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi

lemma size (i : ℕ) (hi : i ∈ W.I ∨ i ∈ W.J) : i ≤ 4*A := by
  rcases hi with hi|hi
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact index_bound _ (W.frame.bound _ (W.sub hu))
  have hh := width_sites (mem_sdiff.mp hi).1
  change i ≤ 2*(2*A) at hh
  omega

lemma separates : Separated D.P (D.FlagsAt W.I W.J) := by
  apply row_separated σ L W.frame W.sub D.env.primes W.setup.noQ
  intro p hp
  exact (Nat.cast_lt (α:=ℝ)).mp (by rw [Nat.cast_mul,Nat.cast_ofNat]
                                    linarith [W.AH,W.setup.extra_h p hp])

lemma works : D.Works W.I W.J W.r .ordinary :=
  D.env.roots (D.fits W.card.le W.small) (W.roots.ordinary) (W.roots.injective W.separates)

lemma unit {i : ℕ} (hi : i ∈ W.I) : (W.coordinate i).A.Coprime L.Q := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  have hm := W.frame.bound u (W.sub hu)
  have he := index_eq σ W.start_ok hm 0
  simp only [Line.val,mul_zero,add_zero] at he
  unfold coordinate
  rw [he,Nat.coprime_comm]
  apply Nat.coprime_of_dvd
  intro p hp hd
  have hn := W.allowed p hp hd u (W.sub hu)
  cases σ with
  | first => exact hn
  | second =>
    have hh := W.start_ok
    exact fun h => hn ((Nat.modEq_iff_dvd' (by omega : u ≤ L.A)).mpr h).symm

lemma prime_works {i : ℕ} (hi : i ∈ W.I) :
    D.Works (W.I.erase i) W.J W.r (.prime (W.coordinate i) (W.unit hi)) := by
  have hsub := D.subset (erase_subset i W.I) (Subset.refl W.J)
  have hs : Separated D.P (D.FlagsAt (W.I.erase i) W.J) :=
    fun p hp j k hj hk => W.separates p hp j k (hsub hj) (hsub hk)
  apply D.env.roots (D.fits ((card_le_card (erase_subset ..)).trans W.card.le) W.small) _
    (W.roots.injective hs)
  refine W.roots.prime_mem D.env.primes (W.unit hi) (atIndex_eq W.start_ok i)
    W.separates hsub (fun _ hp => mem_union_left _ (mem_product.mpr ⟨hi,hp⟩)) ?_
  intro p _ hh
  rcases mem_union.mp hh with h|h
  · exact (notMem_erase _ _) (mem_product.mp h).1
  exact disjoint_left.mp W.disj hi (mem_product.mp h).1

lemma site_size {i t : ℕ} (ht : t ≤ 8*v) (hi : i ∈ W.I ∨ i ∈ W.J) :
    X/5 ≤ (site L (2*A) i t:ℝ) ∧ (site L (2*A) i t:ℝ) ≤ X := by
  have hi' : (i:ℝ) ≤ 4*A := by exact_mod_cast W.size _ hi
  have h₁ : L.A ≤ L.val t := Nat.le_add_right ..
  have h₂ := L.mono.monotone ht
  have h₃ : 2*A ≤ L.val t+i := le_trans (W.start_ok.trans h₁) (Nat.le_add_right ..)
  rw [site,Nat.cast_sub h₃,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · linarith [W.dom.low,Nat.cast_le (α:=ℝ) |>.mpr h₁,Nat.cast_nonneg (α:=ℝ) i]
  linarith [W.dom.high,Nat.cast_le (α:=ℝ) |>.mpr h₂]

lemma band {i : ℕ} (hi : i ∈ W.I) : Fourier.Band X (W.coordinate i) 0 (8*v) := by
  refine ⟨Nat.zero_le _,?_,?_⟩
  · rw [coordinate,atIndex_site W.start_ok]
    exact (W.site_size (Nat.zero_le _) (Or.inl hi)).1
  rw [coordinate,atIndex_site W.start_ok]
  exact (W.site_size le_rfl (Or.inl hi)).2

lemma wt_nonneg (t : ℕ) : 0 ≤ W.wt t := D.weight_nn .. 

lemma bounded {t : ℕ} (ht : t ∈ Ioc 0 (8*v)) : W.wt t ≤ exp (capLog D.k D.x) := by
  have hx := W.setup.X_pos
  have h : 2*A ≤ L.val t := W.start_ok.trans (Nat.le_add_right ..)
  have aux (i : ℕ) (hi : i ∈ W.I ∨ i ∈ W.J) :
      0 < site L (2*A) i t ∧ (site L (2*A) i t:ℝ) ≤ X :=
    ⟨Nat.cast_pos.mp ((by linarith : 0 < X/5).trans_le (W.site_size (mem_Ioc.mp ht).2 hi).1),(W.site_size (mem_Ioc.mp ht).2 hi).2⟩
  apply W.setup.cap W.disj W.card.le W.small
  · rw [W.setup.logX]
    exact W.roots.hits h (fun i hi => aux i (.inl hi)) (Subset.refl D.P)
  rw [W.setup.logX]
  exact W.roots.hits h (fun i hi => aux i (.inr hi)) D.env.sub

lemma point_leak {t : ℕ} (ht : t ∈ Ioc 0 (8*v)) :
    W.wt t * ind (¬ Clean σ (L.val t) A T) ≤ ∑ j ∈ W.J, D.missed W.I W.J W.r j t := by
  unfold ind
  split
  · next hn =>
    have hx := W.setup.X_pos
    have hs : X/5 ≤ (L.val t:ℝ) := by
      have hl : L.A ≤ L.val t := Nat.le_add_right ..
      linarith [W.dom.low,Nat.cast_le (α:=ℝ) |>.mpr hl,Nat.cast_nonneg (α:=ℝ) A]
    have hb : L.Q + 2*A < L.val t := by
      apply (Nat.cast_lt (α:=ℝ)).mp
      push_cast
      linarith [W.setup.roomQ,show (A:ℝ) ≤ L.Q by exact_mod_cast W.AQ]
    have hlow : 2*A ≤ L.val t := by omega
    obtain ⟨j,hj,hp⟩ := bad_site hlow hb W.frame W.sub W.start_ok hn
    have hm := W.roots.prime_miss D.env.primes D.env.sub hlow
      (fun p hh => (Nat.cast_lt (α:=ℝ)).mp
        ((W.setup.prime_limit _ hh).trans_le ((show X/10 ≤ X/5 by linarith).trans
          (W.site_size (mem_Ioc.mp ht).2 (Or.inr hj)).1))) hp
    rw [mul_one,wt,D.at_miss W.disj hj hm]
    exact single_le_sum (s:=W.J) (f:=fun i => D.missed W.I W.J W.r i t)
      (fun i _ => D.missed_nn W.I W.J W.r i t) hj
  rw [mul_zero]
  exact sum_nonneg fun i _ => D.missed_nn W.I W.J W.r i t

end Choice
end
end Goldbach.Triple
