import Analytic.Shared.Twist
import Analytic.Shared.Grid
import Analytic.Weights.RowSample

/-! # One-variable inputs for simultaneous targets -/
namespace Goldbach.Shared
open Finset Real Weights _root_.Goldbach.Fourier
noncomputable section

def regularRow (D : Design) (Z : ℝ) (Q : ℕ) (ν : Mass) : Prop :=
  ∀ s : ℚ, (s.den:ℝ) ≤ Z^32 → s.den ∣ period D.P →
    ‖ν.amp (wave ((s:ℝ)/Q))‖ ≤ 18 * rateAt D s

def active (D : Design) (Z : ℝ) := (nonzero Z).filter (fun s => s.den ∣ period D.P)

structure ThirdInput (D : Design) (X Z R A : ℝ) (L : Line) (W : SievePoly) : Prop where
  base : Minorant X Z R A 1 L W
  vanish : ∀ s ∈ nonzero Z, ¬s.den ∣ period D.P → Fourier.coeff L W s = 0
  coeff : ∀ s ∈ active D Z, ‖Fourier.coeff L W s‖ ≤
    32 * (Shared.factor (rightFactor D.B D.k) s * Shared.factor (leftFactor D.B D.k D.x) s)

variable {D : Design} {X Z V R : ℝ} {Q l h a d A : ℕ} {σ : Side} {S T : SetP}

lemma refined_error (H : Setup D X Z V Q) (hL : Long X Q l h) {s : ℚ}
    (hs : (s.den:ℝ) ≤ Z^32) (hd : s.den ∣ period D.P) :
    D.sumLimit * (4 * D.modLimit * s.den) ≤ len l h * rateAt D s := by
  have hz := H.Z_pos
  have hZ := H.margin.z
  have hs0 : 0 < (s.den:ℝ) := by exact_mod_cast s.den_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (rateAt_lower hd) (H.len_pos hL).le)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ hs0]
  calc
    _ ≤ Z * (4 * Z * Z^32) * Z^32 := by
      have hm := Setup.mod_pos (D:=D)
      have hc := Setup.cost_pos (D:=D)
      gcongr <;> first | exact H.cost_le | exact H.mod_le
    _ = 4 * Z^66 := by ring
    _ ≤ Z * Z^66 := by gcongr; linarith
    _ = Z^67 := by ring
    _ ≤ _ := (H.margin.pow_le (by decide)).trans (H.len_lower hL)

theorem row_input (W : Row D X Z V Q σ a d A S T) :
    regularRow D Z Q W.raw.normalize := by
  intro s hs hd
  rw [W.raw_spectrum,norm_div,norm_mul,wave,norm_e,one_mul,Complex.norm_of_nonneg W.raw_pos.le,
    div_le_iff₀ W.raw_pos]
  have hw := D.weight_expansion W.card.le W.small W.r
  have he := (hw.transfer D.env.primes.pos Setup.mod_pos.le W.long.ord s).trans
    (refined_error W.setup W.long hs hd)
  have ht := weight_twist W.disj W.card.le W.small W.works hd
  have hl := W.setup.len_pos W.long
  have hrate := rateAt_pos D s
  have hn := mul_pos hl hrate
  have hx := norm_le_norm_sub_add (twistedSum W.wt W.l W.h s)
    (((W.h:ℂ)-W.l) * complete .ordinary (period D.P) W.wt s)
  have hw' := W.raw_lower
  rw [Row.wt] at hx ⊢
  unfold Row.volume at hw'
  unfold len at hl
  rw [norm_mul,←Complex.ofReal_natCast W.h,←Complex.ofReal_natCast W.l,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at hx
  unfold len at *
  push_cast at hx
  linarith only [hx,he,mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_left (D.normal_ge W.I W.J) hn.le,
    mul_le_mul_of_nonneg_right hw' hrate.le]

theorem sample_input (H : Setup D X Z V Q) (hap : APAt X) (F : Frame S d A) (hd : A ∣ Q)
    (ha : (A:ℝ) ≤ Goldbach.H X) (σ : Side) (a : ℕ) (T : SetP)
    (hT : T ⊆ S) (ht : T.card = D.k) (hs : Sparse A Q a D.h) (hall : Allowed σ Q a T) :
    ∃ μ, Sample σ X (V/X) A Q a T μ ∧ regularRow D Z Q μ := by
  obtain ⟨r,hr⟩ := roots_exist (L:=start a Q H.qpos) D.env.primes H.noQ (2*A)
  let W : Row D X Z V Q σ a d A S T :=
    ⟨H,hap,RowFrame.of_frame F hd,Nat.le_of_dvd H.qpos hd,hd,ha,hT,ht,hs,hall,r,hr⟩
  exact ⟨W.raw.normalize,W.sample,row_input W⟩

theorem third_input (H : Setup D X Z V Q) (ht : Tolerable D.x 1)
    (L : Line) (hq : L.Q = Q) (ha : L.A < Q) (hl : L.A.Coprime Q)
    (hr : 0 ≤ R) (hR : R ≤ H₀ X) (hf : FewNeighbours Q D.h R) :
    ∃ W, ThirdInput D X Z R V L W := by
  rw [← hq] at hl
  let J := neighbours L ⌊R⌋₊
  have hj : J.card ≤ D.h := by
    apply (card_le_card (erase_subset ..)).trans
    unfold sites
    rw [hq]
    exact hf _
  have hs : ∀ p ∈ D.B, 2*⌊R⌋₊ < p := by
    intro p hp
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    linarith [Nat.floor_le hr,H.extra_h₀ p hp]
  obtain ⟨r,root⟩ := roots_exist (L:=L) D.env.primes (by rw [hq]; exact H.noQ) ⌊R⌋₊
  have hw : D.Works ∅ J r (.prime L hl) := third_ready root hl hj hs
  have hi : (∅:Finset ℕ).card ≤ D.k := by simp
  obtain ⟨W,hW,hc,hm⟩ := D.lower_expansion L.Q L.pos hi hj r
  have hs' : CompatiblePeriod W (period D.P) := fun _ hi => (hm _ hi).1
  refine ⟨W,⟨⟨hc.trans H.cost,?_⟩,D.lower_main (disjoint_empty_left _) hi hj hl hw H.huge hs' hW,
    H.cheap_lower (disjoint_empty_left _) hi hj zero_lt_one ht hq hl hw hs' hW,?_,?_⟩,?_,?_⟩
  · intro i h
    rw [Nat.cast_mul,hq]
    exact (mul_le_mul_of_nonneg_left (hm i h).2 (Nat.cast_nonneg Q)).trans H.moduli
  · intro t ht'
    rw [hW]
    exact H.lower_cap hq ha hR hr hj root ht'
  · intro t ht' h _
    rw [hW] at h
    exact H.away hq ha hR hr root ht' h
  · intro s hsn hn
    have hden : (s.den:ℝ) ≤ Z^32 := (den_le (mem_erase.mp hsn).2).trans
      (H.margin.pow_le (by decide))
    rw [D.lower_coeff hl hs' hW,complete_vanish hn (D.raw_period hi hj r)
      (H.supported hden hl hq),mul_zero]
  intro s hs
  have hN := D.normal_pos ∅ J
  rw [D.lower_coeff hl hs' hW,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) hN)]
  apply (mul_le_mul_of_nonneg_left
    (raw_twist (disjoint_empty_left _) hi hj hw (mem_filter.mp hs).2 H.huge)
    (by positivity : 0 ≤ 8 / D.normal ∅ J)).trans_eq
  field_simp
  ring

end
end Goldbach.Shared
