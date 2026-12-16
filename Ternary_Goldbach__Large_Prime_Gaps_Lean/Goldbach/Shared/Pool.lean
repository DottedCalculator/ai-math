import Goldbach.Sieve
import Goldbach.Divisors

/-! # A fixed probability distribution of first pairs for each length

For every target the set of first pairs with too few completions has
small probability in this same distribution. In particular a union bound
allows a single first pair to work for many targets.
-/
namespace Goldbach.Shared
open Finset
noncomputable section

def Complete (X c M : ℝ) (g N p : ℕ) :=
  Many M fun qr : ℕ × ℕ => Witness X c N g p qr.1 qr.2

structure FirstPair (X c : ℝ) (g p : ℕ) : Prop where
  pair : Pair p g (c * H X)
  lo : InRange X p
  hi : InRange X (p+g)
  symmetric : Symmetric p g

structure Pool (X c M w : ℝ) (g : ℕ) where
  μ : Mass
  offset : ℕ
  cap : ℝ
  cap_pos : 0 < cap
  prob : μ.total = 1
  small : cap ≤ w
  size : M*cap ≤ 1/2
  atoms : μ.Cap cap
  pair : μ.On (fun i => FirstPair X c g (i+offset))
  fails : ∀ N, Target X N →
    (μ.restrict (fun i => ¬Complete X c M g N (i+offset))).total ≤ w

/-- The stronger mixer has to work for any normalized restriction
of the first measure that originally carried at least w mass. -/
structure Robust {X c M : ℝ} {k D : ℕ} {S : Finset ℕ}
    (A : Sieve X c M k D S) (w : ℝ) : Prop where
  pos : 0 < w
  small : A.u * (k:ℝ)^3 ≤ w
  size : M * (A.u * (k:ℝ)^3) ≤ 1/2
  mix : ∀ a b N, Target X N → Joint A.Q a b N →
    ∀ ν g, A.usable .second b ν → TestMass g ν k →
    ∀ f : Mass, f.total = 1 → f.Cap (A.u * (k:ℝ)^3 / w) →
      f.On (fun x => LeftBand X x ∧ x ≡ a [MOD A.Q]) →
        Nonempty (Mixer f g N (c * H₀ X) A.A)

variable {X c M w τ δ : ℝ} {k d D a b z g N x : ℕ} {S : Finset ℕ} {e : Edge}
  {A : Sieve X c M k D S}

lemma first_of_left (_hX : 0 < X) (hD : (D:ℝ) ≤ X/100)
    (F : Frame S d D) (he : e ∈ edges S) (h : LeftHit X (c * H X) D e x) :
    FirstPair X c (width e) (x+e.1) := by
  have hr := (Nat.add_modEq_left_iff.mpr (F.aligned _ he)).trans
    (h.residue.of_dvd (F.divides _ he))
  have ha : e.1 < e.2 := (mem_edges.mp he).2.2
  have ha' : (e.1:ℝ) < e.2 := by exact_mod_cast ha
  have hb : (e.2:ℝ) ≤ D := by exact_mod_cast F.bound _ (mem_edges.mp he).2.1
  obtain ⟨hl,hu⟩ := h.band
  refine ⟨h.pair,?_,?_,(symmetric_iff_modEq h.pair.gap.left.one_le).mpr hr⟩
  · constructor <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) e.1]
  rw [width,add_assoc,Nat.add_sub_cancel' ha.le]
  constructor <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) e.2]

lemma complete_of_left (hX : 0 < X) (hD : (D:ℝ) ≤ X/100)
    (F : Frame S d D) (he : e ∈ edges S) (hn : Target X N)
    (hc : Compatible D N z) (hl : LeftHit X (c*H X) D e x)
    (h : Many M fun y => RightHit X (c*H X) D z e y ∧ Third N x y (c*H₀ X)) :
    Complete X c M (width e) N (x+e.1) := by
  apply h.map (fun y => (y-e.2,N-x-y))
  · rintro y ⟨hy,ht⟩
    exact assemble hX hD F he hn hc hl hy ht
  intro i j hi hj hij
  have h1 := offset_le hX hD F he hi.1.band
  have h2 := offset_le hX hD F he hj.1.band
  have heq : i - e.2 = j - e.2 := congrArg Prod.fst hij
  omega

lemma mixer_completion {μ ν : Mass} {u R V : ℝ}
    (m : Mixer μ ν N R V) (hf : μ.total = 1) (hg : ν.total = 1)
    (hcap : ν.Cap u) (hu : 0 < u) (hv : 0 < V) (hloss : M * (u*V) ≤ 1/4) :
    ∃ x ∈ μ.carrier, Many M (fun y => y ∈ ν.carrier ∧ Third N x y R) := by
  have h := m.lower hf hg
  have hgood : ∃ x ∈ μ.carrier, 1/4 < ν.avg (m.kernel x) := by
    by_contra! he
    have hh := μ.avg_mono (g:=fun _ => 1/4) he
    rw [Mass.avg_const,hf] at hh
    linarith
  obtain ⟨x,hx,havg⟩ := hgood
  refine ⟨x,hx,?_⟩
  apply (Mass.many_above hg hcap hu hv (m.upper x hx) le_rfl
    (by linarith : 0+M*(u*V) ≤ ν.avg (m.kernel x))).mono
  exact fun y hy => ⟨hy.1,m.supports _ hx _ hy.1 hy.2⟩

namespace Robust
variable (h : Robust A w)
include h

theorem failure (hk : 2 ≤ k) (hX : 0 < X) (hD : (D:ℝ) ≤ X/100)
    (F : Frame S d D) (he : e ∈ edges S) (hn : Target X N)
    (hc : Compatible D N z) (hj : Joint A.Q a b N)
    (ha : a ≡ 1 [MOD D]) (hb : b ≡ z [MOD D]) {f g : Mass}
    (hf : A.Selected .first a e f) (hg : A.Selected .second b e g) :
    (f.restrict (fun i => ¬Complete X c M (width e) N (i+e.1))).total ≤ w := by
  let Fbad := f.restrict (fun i => ¬Complete X c M (width e) N (i+e.1))
  by_contra! hbad
  have hpos := h.pos.trans hbad
  have hu : 0 < A.u * (k:ℝ)^3 :=
    mul_pos A.u_pos (pow_pos (by exact_mod_cast (show 0 < k by omega)) _)
  have hsub : Fbad.carrier ⊆ f.carrier := fun _ h => (Mass.mem_restrict.mp h).1
  have cap : Fbad.Cap (A.u * (k:ℝ)^3) := fun _ hh => hf.cap _ (hsub hh)
  obtain ⟨ν,hν,hg'⟩ := hg.minorized
  obtain ⟨m⟩ := h.mix _ _ _ hn hj ν g hν hg' Fbad.normalize (Mass.normalize_total hpos)
    (Mass.cap_normalize cap hbad.le h.pos) (fun _ hi =>
    ⟨hf.band _ (hsub hi),hf.residue _ (hsub hi)⟩)
  obtain ⟨x,hx,hgood⟩ := mixer_completion m (Mass.normalize_total hpos)
    hg'.prob hg.cap hu A.A_pos A.loss
  have hx' := hsub hx
  apply (Mass.mem_restrict.mp (show x ∈ Fbad.carrier from hx)).2
  apply complete_of_left hX hD F he hn hc
    ⟨hf.band x hx',((hf.residue x hx').of_dvd A.cover.multiple).trans ha,hf.hits x hx'⟩
  exact hgood.mono fun y hy =>
    ⟨⟨hg.band _ hy.1,((hg.residue _ hy.1).of_dvd A.cover.multiple).trans hb,
      hg.hits _ hy.1⟩,hy.2⟩

/-- Mark one edge before seeing the target. Keep the very same left-hand
measure for every completion problem on this edge. -/
theorem pool (hk : 2 ≤ k) (F : Admissible X τ δ k d D S) (hX : 2 ≤ X)
    (hD : (D:ℝ) ≤ X/100) (hr : c * H X < d) :
    ∃ e ∈ edges S, Nonempty (Pool X c M w (width e)) := by
  obtain ⟨a,ha,hs,havoid⟩ := A.cover.chooseClass 1 (leftEx S) F.left_size F.toFrame.left_ok
  let left := fun e => ∃ μ, A.Selected .first a e μ
  let right := fun e N z => ∃ b, b ≡ z [MOD D] ∧ Joint A.Q a b N ∧
    ∃ ν, A.Selected .second b e ν
  let works := fun e N => ∃ z, Compatible D N z ∧ right e N z
  have first : ∀ T ⊆ S, T.card = k → ∃ e ∈ edges T, left e := by
    intro T ht hcard
    exact A.select hk F.toFrame hD hr ht hcard hs ((allowed_left havoid).subset ht)
  have second : ∀ T ⊆ S, T.card = k → ∀ (f : Edge → ℕ) (z : ℕ),
      D.Coprime z → (∀ e ∈ edges T, Target X (f e) ∧ Compatible D (f e) z) →
      ∃ e ∈ edges T, right e (f e) z := by
    intro T ht hc f z hunit hcomp
    have hok := F.toFrame.right_ok ht ha hunit (fun e he => (hcomp e he).2)
    obtain ⟨b,hb,hb',hbex⟩ := A.cover.chooseClass z (rightEx T a f) (right_size hc a f) hok
    obtain ⟨hbT,hj⟩ := allowed_right hbex
    obtain ⟨e,he,v⟩ := A.select hk F.toFrame hD hr ht hc hb' hbT
    exact ⟨e,he,b,hb,hj _ he,v⟩
  have ans : ∀ T ⊆ S, T.card = k → ∀ f : Edge → ℕ, ∀ b : RequestColor (smallCutoff k),
      (∀ e ∈ edges T, Target X (f e) ∧ requestColor D (smallCutoff k) (f e) = b) →
        ∃ e ∈ edges T, works e (f e) := by
    intro T hT ht f b hf
    have hcard : (edges T).card + 1 < smallCutoff k := by
      have := edges_card_le T
      rw [ht] at this
      unfold smallCutoff
      omega
    obtain ⟨z,hz,hc⟩ := common_class (edges T) f F.Dpos hcard
      (fun e he => ⟨(hf e he).1.two_le hX,(hf e he).1.1⟩) b (fun e he => (hf e he).2)
    obtain ⟨e,he,hr⟩ := second T hT ht f z hz (fun i hi => ⟨(hf i hi).1,hc i hi⟩)
    exact ⟨e,he,z,hc e he,hr⟩
  obtain ⟨e,he,⟨f,hf⟩,hall⟩ := universal_edge (requestColor D (smallCutoff k))
    (Target X) left works F.count.ge first ans
  obtain ⟨_,_,hf'⟩ := hf.minorized
  have hu : 0 < A.u * (k:ℝ)^3 :=
    mul_pos A.u_pos (pow_pos (by exact_mod_cast (show 0 < k by omega)) _)
  refine ⟨e,he,⟨⟨f,e.1,_,hu,hf'.prob,h.small,h.size,hf.cap,?_,?_⟩⟩⟩
  · intro i hi
    exact first_of_left (by linarith) hD F.toFrame he
      ⟨hf.band _ hi,((hf.residue _ hi).of_dvd A.cover.multiple).trans ha,hf.hits _ hi⟩
  intro N hn
  obtain ⟨z,hz,b,hb,hj,g,hg⟩ := hall N hn
  exact h.failure hk (by linarith) hD F.toFrame he hn hz hj ha hb hf hg

end Robust
end
end Goldbach.Shared
