import Goldbach.Power.Parameters
import Goldbach.Triple.Statement

/-! # Scale and multiplicity of the selected lengths -/
namespace Goldbach.Power.Schedule
open Finset Real Filter Triple Weights
noncomputable section
open Classical

variable {k b : ℕ} (C : Schedule k b) {τ Y : ℝ} {m u : ℕ}

def fraction (τ : ℝ) := τ/(8*C.L*C.F.card)

lemma fraction_pos (ht : 0 < τ) : 0 < C.fraction τ := by
  have := C.pos
  have := C.fpos
  unfold fraction; positivity

structure Interval (τ Y : ℝ) (m : ℕ) : Prop where
  pos : 0 < m
  first : C.T ≤ m
  many : 8*C.F.card ≤ m
  lower : τ*Y/4 ≤ C.diameter m
  upper : (C.diameter (2*m):ℝ) ≤ τ*Y
  count : 2*C.fraction τ*Y*C.F.card ≤ m
  gap : C.fraction τ*Y < m

lemma intervals (ht : 0 < τ) :
    ∀ᶠ Y : ℝ in atTop, ∃ m : ℕ, C.Interval τ Y m := by
  have hL : 0 < (C.L:ℝ) := Nat.cast_pos.mpr C.pos
  have hF : 0 < (C.F.card:ℝ) := Nat.cast_pos.mpr C.fpos
  let N := C.T + 8*C.F.card + 2
  filter_upwards [eventually_ge_atTop (↑N*(2*C.L)/τ),eventually_gt_atTop (0:ℝ)] with Y hY hy
  let x := τ*Y/(2*C.L)
  let m := ⌊x⌋₊
  have hN : (N:ℝ) ≤ x := by
    rw [show x = τ*Y/(2*C.L) from rfl,le_div_iff₀ (by positivity)]
    linarith [(div_le_iff₀ ht).mp hY]
  have hm : N ≤ m := Nat.le_floor hN
  unfold N at hm
  have hl : τ*Y/4 ≤ (C.L:ℝ)*m := by
    have h : x/2 ≤ (m:ℝ) := by
      have hb : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      have he : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
      linarith
    rw [show x = τ*Y/(2*C.L) from rfl,div_right_comm,div_le_iff₀ (by positivity)] at h
    linarith
  have hu := (le_div_iff₀ (by positivity)).mp
    (show (m:ℝ) ≤ τ*Y/(2*C.L) from Nat.floor_le (by unfold x; positivity : 0 ≤ x))
  have hc : 2*C.fraction τ*Y*C.F.card ≤ m := by
    unfold fraction
    field_simp
    linarith only [hl]
  refine ⟨m,by omega,by omega,by omega,?_,?_,hc,?_⟩
  · simpa only [diameter,Nat.cast_mul] using hl
  · unfold diameter
    push_cast
    linarith only [hu]
  have hp := mul_pos (C.fraction_pos ht) hy
  have hf : 1 ≤ (C.F.card:ℝ) := by exact_mod_cast C.fpos
  linarith only [hc,hp,le_mul_of_one_le_right hp.le hf]

lemma bounds (h : C.Interval τ Y m) {t : ℕ} (ht : t ∈ Icc m (2*m)) :
    τ*Y/4 ≤ C.diameter t ∧ (C.diameter t:ℝ) ≤ τ*Y :=
  ⟨h.lower.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (mem_Icc.mp ht).1)),
    (Nat.cast_le.mpr (Nat.mul_le_mul_left C.L (mem_Icc.mp ht).2)).trans h.upper⟩

theorem collect (h : C.Interval τ Y m) (ht : τ ≤ 1) (hy : 0 < Y)
    (hp : (∑ r ∈ primeSlice u (C.diameter (2*m)), 1/(r:ℝ)) ≤ 1/(8*(↑(C.L*C.F.card:ℕ):ℝ)))
    (P : ℕ → Prop)
    (hm : ∀ t ∈ Icc m (2*m), C.Smooth u t → ∃ e ∈ C.E t, P e.g) :
    ∃ G : Finset ℕ, Triple.Lengths Y (C.fraction τ) G ∧ ∀ g ∈ G, P g := by
  obtain ⟨T,hT,hcard,hsm⟩ := C.smooth_parameters h.first h.pos h.many hp
  obtain ⟨G,hG,hg⟩ := C.length_count h.first P hT (fun t hh => hm t (hT hh) (hsm _ hh))
  refine ⟨G,⟨?_,fun g he => (hg g he).1,?_⟩,fun g he => (hg g he).2.2.2⟩
  · have hf := Nat.cast_pos (α:=ℝ) |>.mpr C.fpos
    have h₁ : (m:ℝ) ≤ 2*((C.F.card:ℝ)*G.card) :=
      by exact_mod_cast (hcard.trans (Nat.mul_le_mul_left 2 hG))
    apply le_of_mul_le_mul_right _ hf
    linarith only [h.count,h₁]
  intro g he
  obtain ⟨_,hl,hu,_⟩ := hg g he
  exact ⟨h.gap.le.trans (Nat.cast_le.mpr hl),(Nat.cast_le.mpr hu).trans
    (h.upper.trans (mul_le_of_le_one_left hy.le ht))⟩

end
end Goldbach.Power.Schedule
