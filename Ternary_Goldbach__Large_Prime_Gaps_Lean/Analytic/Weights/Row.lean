import Analytic.Weights.WindowMass

/-! # The one-row construction on a chosen progression -/
namespace Goldbach.Weights
open Finset Real _root_.Goldbach.Fourier
noncomputable section

/-- T is the set of selected offsets. The other survivors, J, must be deleted. -/
structure Row (D : Design) (X Z V : ℝ) (Q : ℕ) (σ : Side) (a d A : ℕ)
    (S T : Finset ℕ) where
  setup : Setup D X Z V Q
  ap : APAt X
  frame : RowFrame S d A Q
  AQ : A ≤ Q
  divides : A ∣ Q
  AH : (A:ℝ) ≤ H X
  sub : T ⊆ S
  count : T.card = D.k
  sparse : Sparse A Q a D.h
  permitted : Allowed σ Q a T
  r : Flag → ℕ
  roots : RootData D.P (start a Q setup.qpos) (2*A) r

namespace Row
variable {D : Design} {X Z V : ℝ} {Q : ℕ} {σ : Side} {a d A : ℕ}
  {S T : Finset ℕ} (W : Row D X Z V Q σ a d A S T)

def L := start a Q W.setup.qpos
def I (_W : Row D X Z V Q σ a d A S T) := required σ A T
def J := rejected σ W.L A T
def l (_W : Row D X Z V Q σ a d A S T) := beginAt σ X Q
def h (_W : Row D X Z V Q σ a d A S T) := endAt σ X Q
def wt := D.weight W.I W.J W.r
def volume := len W.l W.h * D.normal W.I W.J
def coordinate (W : Row D X Z V Q σ a d A S T) (i : ℕ) :=
  atIndex W.L (2*A) i

lemma card : W.I.card = D.k :=
  (card_image_iff.mpr (index_inj σ W.frame W.sub)).trans W.count

lemma small : W.J.card ≤ D.h := rejected_card σ T _ W.AQ W.sparse
lemma disj : Disjoint W.I W.J := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi

lemma long : Long X Q W.l W.h :=
  ⟨(row_interval σ W.setup.qpos W.setup.X_pos W.setup.roomQ).2,
    (row_interval σ W.setup.qpos W.setup.X_pos W.setup.roomQ).1⟩

lemma band {t : ℕ} (ht : t ∈ Ioc W.l W.h) : σ.band X (W.L.val t) :=
  row_band W.setup.qpos a W.setup.X_pos W.setup.roomQ ht

lemma size (i : ℕ) (hi : i ∈ W.I ∨ i ∈ W.J) : i ≤ 4*A := by
  rcases hi with hi|hi
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact index_bound _ (W.frame.bound _ (W.sub hu))
  have hh := width_sites (mem_sdiff.mp hi).1
  change i ≤ 2*(2*A) at hh
  omega

lemma start_ok : 2*A ≤ W.L.A := start_margin a _ W.AQ

lemma separates : Separated D.P (D.FlagsAt W.I W.J) := by
  apply row_separated σ W.L W.frame W.sub D.env.primes W.setup.noQ
  intro p hp
  exact (Nat.cast_lt (α:=ℝ)).mp (by rw [Nat.cast_mul,Nat.cast_ofNat]
                                    linarith [W.AH,W.setup.extra_h p hp])

lemma works : D.Works W.I W.J W.r .ordinary :=
  D.env.roots (D.fits W.card.le W.small) (W.roots.ordinary) (W.roots.injective W.separates)

lemma unit {i : ℕ} (hi : i ∈ W.I) : (W.coordinate i).A.Coprime (W.coordinate i).Q :=
  required_unit _ W.AQ W.frame W.sub W.permitted hi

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

lemma site_size {i t : ℕ} (ht : t ∈ Ioc W.l W.h) (hi : i ∈ W.I ∨ i ∈ W.J) :
    X/10 ≤ (site W.L (2*A) i t:ℝ) ∧ (site W.L (2*A) i t:ℝ) ≤ X :=
  row_sites_size W.setup.X_pos ((Nat.cast_le.mpr W.AQ).trans W.setup.roomQ)
    (W.band ht) (W.size i hi) W.start_ok

lemma wt_nonneg (t : ℕ) : 0 ≤ W.wt t := D.weight_nn .. 

lemma bounded {t : ℕ} (ht : t ∈ Ioc W.l W.h) : W.wt t ≤ exp (capLog D.k D.x) := by
  have hx := W.setup.X_pos
  have h : 2*A ≤ W.L.val t := W.start_ok.trans (Nat.le_add_right ..)
  have aux (i : ℕ) (hi : i ∈ W.I ∨ i ∈ W.J) :
      0 < site W.L (2*A) i t ∧ (site W.L (2*A) i t:ℝ) ≤ X :=
    ⟨Nat.cast_pos.mp ((by linarith : 0 < X/10).trans_le (W.site_size ht hi).1),(W.site_size ht hi).2⟩
  apply W.setup.cap W.disj W.card.le W.small
  · rw [W.setup.logX]
    exact W.roots.hits h (fun i hi => aux i (.inl hi)) (Subset.refl D.P)
  rw [W.setup.logX]
  exact W.roots.hits h (fun i hi => aux i (.inr hi)) D.env.sub

lemma volume_pos : 0 < W.volume := mul_pos (W.setup.len_pos W.long) (D.normal_pos ..)

lemma bounds :
    W.volume / 6 ≤ ∑ t ∈ Ioc W.l W.h, W.wt t ∧
    (∑ t ∈ Ioc W.l W.h, W.wt t) ≤ 3 * W.volume :=
  W.setup.total_weight W.long W.disj W.card.le W.small W.works

lemma point_leak {t : ℕ} (ht : t ∈ Ioc W.l W.h) :
    W.wt t * ind (¬ Clean σ (W.L.val t) A T) ≤ ∑ j ∈ W.J, D.missed W.I W.J W.r j t := by
  unfold ind
  split
  · next hn =>
    have hx := W.setup.X_pos
    have hs : X/5 ≤ (W.L.val t:ℝ) := by
      have h := W.band ht
      cases σ <;> simp only [Side.band,LeftBand,RightBand] at h <;> linarith
    have hb : W.L.Q + 2*A < W.L.val t := by
      change Q + 2*A < W.L.val t
      apply (Nat.cast_lt (α:=ℝ)).mp
      push_cast
      linarith [W.setup.roomQ,show (A:ℝ) ≤ Q by exact_mod_cast W.AQ]
    have hlow : 2*A ≤ W.L.val t := by omega
    obtain ⟨j,hj,hp⟩ := bad_site hlow hb W.frame W.sub W.start_ok hn
    have hm := W.roots.prime_miss D.env.primes D.env.sub hlow
      (fun p hh => (Nat.cast_lt (α:=ℝ)).mp
        ((W.setup.prime_limit _ hh).trans_le (W.site_size ht (Or.inr hj)).1)) hp
    rw [mul_one,wt,D.at_miss W.disj hj hm]
    exact single_le_sum (s:=W.J) (f:=fun i => D.missed W.I W.J W.r i t)
      (fun i _ => D.missed_nn W.I W.J W.r i t) hj
  rw [mul_zero]
  exact sum_nonneg fun i _ => D.missed_nn W.I W.J W.r i t

end Row
end
end Goldbach.Weights
