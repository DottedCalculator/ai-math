import Analytic.Triple.Grid
import Analytic.Weights.Transfer

/-! # Single-arc estimates on an interval of progression indices

For the ordinary weight, a cell is a single residue condition. For the
prime-weighted version we apply the single-cell prime estimates.
-/
namespace Goldbach.Triple
open Finset Real Weights _root_.Goldbach.Fourier OAI.Problem337.MinorArc
noncomputable section

def transform (w : ℕ) (f : Signal) (α : ℝ) :=
  series 0 w (fun n => (f n:ℂ)) α

structure Approx (X Z : ℝ) (w : ℕ) (f : Signal) (c : ℚ → ℂ) : Prop where
  away : ∀ α : ℝ, Far X Z α → ‖transform w f α‖ ≤ X/Z^4
  close : ∀ α : ℝ, ∀ r ∈ centers Z, ∀ j : ℤ, |α-r-j| < radius X Z →
    ‖transform w f α - c r * geom 0 w (α-r)‖ ≤ X/Z^4

variable {X Z α : ℝ} {w A : ℕ} {f : Signal} {P : Line} {W : SievePoly}

lemma plain_far (M : Margins X Z) (hf : Far X Z α) (w : ℕ)
    (c : Cell) (hc : (c.m:ℝ) ≤ Z) :
    ‖transform w c.indicator α‖ ≤ 1/radius X Z := by
  have he : transform w c.indicator α =
      ∑ n ∈ Ioc 0 w with n % c.m = c.r % c.m, (1:ℂ) * wave α n := by
    rw [transform,series,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases he : n % c.m = c.r % c.m <;> simp [Cell.indicator,Cell.hits,Nat.ModEq,he]
  rw [he]
  apply filter_series c.pos c.r _ (fun _ => 1)
  intro a _
  simp only [one_mul]
  apply geom_le M.radius_pos
  intro z
  let r := (0:ℚ)*0 - a/c.m
  have hr : (r.den:ℝ) ≤ Z^16 := by
    have hb := den_mul_sub 0 a c.pos 0
    simp only [Rat.den_zero,one_mul,Nat.cast_zero] at hb
    exact (Nat.cast_le.mpr hb).trans (hc.trans (by simpa using M.pow_le (show 1 ≤ 16 by decide)))
  have hs : Int.fract r ∈ normalizedCenters (maxDen Z) :=
    mem_normalizedCenters.mpr ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
      by rw [fract_den]; exact Nat.le_floor hr⟩
  have hh := hf _ hs (⌊r⌋+z)
  rw [Int.cast_add,←sub_sub,sub_sub α,←Rat.cast_intCast,←Rat.cast_add,
    Int.fract_add_floor] at hh
  simpa [r] using hh

lemma plain_expansion_far (M : Margins X Z) (hf : Far X Z α) (w : ℕ)
    (he : Expansion A Z Z f) :
    ‖transform w f α‖ ≤ X/Z^4 := by
  obtain ⟨W,rfl,hcost,hs⟩ := he
  have hz := M.Zpos
  have hx := M.Xpos
  have h : transform w W.eval α =
      ∑ i ∈ W.I, (W.a i:ℂ) * transform w (W.cell i).indicator α := by
    simp only [transform,series,SievePoly.eval,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring
  rw [h]
  calc
    _ ≤ ∑ i ∈ W.I, |W.a i| * (1/radius X Z) := by
      apply norm_sum_le_of_le
      intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (plain_far M hf w _ (hs i hi).2) (abs_nonneg _)
    _ ≤ Z * (1/radius X Z) := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right hcost (by unfold radius; positivity)
    _ = X/Z^67 := by rw [radius]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hx.le (by positivity) (M.pow_le (by decide))

lemma plain_close (M : Margins X Z) (hw : (w:ℝ) ≤ X) (ha : 0 < A)
    (he : Expansion A Z Z f) {r : ℚ} (hr : r ∈ centers Z)
    {j : ℤ} (hn : |α-r-j| < radius X Z) :
    ‖transform w f α - complete .ordinary A f r * geom 0 w (α-r)‖ ≤ X/Z^4 := by
  let g := fun n => wave r n * (f n:ℂ) - complete .ordinary A f r
  have hz := M.Zpos
  have hx := M.Xpos
  have heq : transform w f α - complete .ordinary A f r * geom 0 w (α-r) =
      series 0 w g (α-r-j) := by
    rw [transform,series,series,geom,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    have hw' : wave (r:ℝ) n * wave (α-r) n = wave α n := by
      rw [wave,wave,wave,←e_add]; congr 1; ring
    unfold g
    rw [shift_int,sub_mul,mul_right_comm (wave r n),hw',mul_comm (wave α n)]
  rw [heq]
  have hg : ∀ n, 0 ≤ n → n ≤ w → ‖∑ i ∈ Ioc 0 n, g i‖ ≤ Z * (4*Z*r.den) := by
    intro n hn _
    simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    simpa only [twistedSum,Nat.cast_zero,sub_zero] using he.transfer ha hz.le hn r
  have hβ : 1 + 8 * (w:ℝ) * |α-r-j| ≤ Z^69 := by
    have hu := mul_le_mul hw hn.le (abs_nonneg _) hx.le
    rw [radius,mul_div_cancel₀ _ hx.ne'] at hu
    have h1 := one_le_pow₀ (n:=68) M.Z1
    rw [pow_succ]
    nlinarith only [hu,h1,M.z]
  apply (partial_bound g _ (Nat.zero_le w) (by positivity) hg).trans
  calc
    _ ≤ Z * (4*Z*Z^16) * Z^69 := by gcongr; exact den_le hr
    _ = 4*Z^87 := by ring
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = 4*Z^91 := by ring
        _ ≤ Z * Z^91 := by gcongr; linarith [M.z]
        _ = Z^92 := by ring
        _ ≤ _ := M.pow_le_X (by decide)

lemma ordinary_approx (M : Margins X Z) (hw : (w:ℝ) ≤ X) (ha : 0 < A)
    (he : Expansion A Z Z f) :
    Approx X Z w f (complete .ordinary A f) :=
  ⟨fun _ hf => plain_expansion_far M hf _ he,fun _ _ hr _ hn => plain_close M hw ha he hr hn⟩

lemma prime_transform (W : SievePoly) (P : Line) (w : ℕ) (α : ℝ) :
    transform w (fun n => W.eval n * theta (P.val n)) α =
      ∑ i ∈ W.I, (W.a i:ℂ) * cellSeries P (W.cell i) 0 w α := by
  simp only [transform,cellSeries,series,SievePoly.eval,Complex.ofReal_sum,
    Complex.ofReal_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma prime_approx (M : Margins X Z) (hap : APAt X) (hb : Band X P 0 w)
    (hw : W.Small P.Q Z) :
    Approx X Z w (fun n => W.eval n * theta (P.val n)) (Fourier.coeff P W) := by
  have hz := M.Zpos
  have hx := M.Xpos
  have pay : ∑ i ∈ W.I, |W.a i| * (10 * (X/Z^6)) ≤ X/Z^4 := by
    rw [←sum_mul]
    calc
      _ ≤ Z * (10 * (X/Z^6)) := mul_le_mul_of_nonneg_right hw.1 (by positivity)
      _ ≤ Z * (Z * (X/Z^6)) := by gcongr; linarith [M.z]
      _ = _ := by field_simp
  constructor
  · intro α hf
    rw [prime_transform]
    apply le_trans _ pay
    apply norm_sum_le_of_le
    intro i hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (minor_cell M hb _ (hw.2 _ hi) hf) (abs_nonneg _)
  intro α r hr j hn
  rw [prime_transform,Fourier.coeff,sum_mul,←sum_sub_distrib]
  apply le_trans _ pay
  apply norm_sum_le_of_le
  intro i hi
  rw [mul_assoc,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (near_bound M hap hb (hw.2 _ hi) hr hn).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end
end Goldbach.Triple
