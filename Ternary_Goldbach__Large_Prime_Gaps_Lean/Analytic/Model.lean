import Analytic.Uniform
import Goldbach.Polynomial

/-!
# Periodic model for a short expansion of congruence indicators

The same estimate holds for every choice of the coefficients, including
signed minorants. It controls the whole residual polynomial, including
frequencies close to major-arc centres.
-/

namespace Goldbach.Fourier
open Finset
noncomputable section

def coeff (P : Line) (W : SievePoly) (r : ℚ) :=
  ∑ i ∈ W.I, (W.a i:ℂ) * cellCoeff P (W.cell i) r

def model (P : Line) (W : SievePoly) (Z : ℝ) (t : ℕ) :=
  ∑ r ∈ centers Z, coeff P W r * wave (-r) t

def residual (P : Line) (W : SievePoly) (Z : ℝ) (t : ℕ) : ℂ :=
  (W.eval t:ℂ) * theta (P.val t) - model P W Z t

lemma model_spectrum (P : Line) (W : SievePoly) (Z : ℝ) (l h : ℕ) (α : ℝ) :
    series l h (model P W Z) α = ∑ i ∈ W.I, (W.a i:ℂ) *
      ∑ r ∈ centers Z, cellCoeff P (W.cell i) r * geom l h (α-r) := by
  simp only [series,model,coeff,sum_mul,mul_sum,geom]
  conv_lhs => rw [sum_comm]; arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro t _
  have he : wave (α-r) t = wave (-r) t * wave α t := by
    rw [wave,wave,wave,← e_add]; congr 1; ring
  rw [he]; ring

lemma residual_spectrum (P : Line) (W : SievePoly) (Z : ℝ) (l h : ℕ) (α : ℝ) :
    series l h (residual P W Z) α =
    ∑ i ∈ W.I, (W.a i:ℂ) * (cellSeries P (W.cell i) l h α -
      ∑ r ∈ centers Z, cellCoeff P (W.cell i) r * geom l h (α-r)) := by
  have hs : series l h (residual P W Z) α =
      (∑ n ∈ Ioc l h, (W.eval n:ℂ) * theta (P.val n) * wave α n) -
      series l h (model P W Z) α := by simp [series,residual,sub_mul,sum_sub_distrib]
  rw [hs, model_spectrum]
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  simp only [SievePoly.eval,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,cellSeries,series,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun n _ => by ring

theorem uniform_model {X Z : ℝ} {l h : ℕ} {P : Line} {W : SievePoly} (M : Margins X Z)
    (hap : APAt X) (hb : Band X P l h) (hw : W.Small P.Q Z) (α : ℝ) :
    ‖series l h (residual P W Z) α‖ ≤ X / Z^4 := by
  have hz := M.Zpos
  have hx := M.Xpos
  rw [residual_spectrum]
  calc
    _ ≤ ∑ i ∈ W.I, |W.a i| * (11 * (X/Z^6)) := by
      apply norm_sum_le_of_le
      intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (uniform_cell M hap hb (hw.2 i hi) α) (abs_nonneg _)
    _ = W.cost * (11 * (X/Z^6)) := (sum_mul ..).symm
    _ ≤ Z * (Z * (X/Z^6)) := by gcongr; exact hw.1; linarith [M.z]
    _ = X/Z^4 := by field_simp

lemma coeff_zero (P : Line) (W : SievePoly) : coeff P W 0 = W.main P := by
  unfold coeff SievePoly.main
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul]
  congr 1
  let c := W.cell i
  have hmod : c.r % c.m ∈ range (c.m*(0:ℚ).den) := by
    simpa using Nat.mod_lt c.r c.pos
  rw [cellCoeff,sum_eq_single_of_mem _ hmod]
  · have he : c.indicator (c.r % c.m) = 1 := ite_eq_left (Nat.mod_modEq ..)
    have he' : (liftCell c 0 (c.r % c.m)).primeDensity P = c.primeDensity P := by
      have hm : (P.val (c.r % c.m)).gcd (P.Q*c.m) = (P.val c.r).gcd (P.Q*c.m) :=
        ((P.hit c _).mpr (Nat.mod_modEq ..)).gcd_eq
      simp only [Cell.primeDensity,liftCell,Rat.den_zero,mul_one,Nat.coprime_iff_gcd_eq_one,hm]
    change (c.indicator (c.r % c.m):ℂ) * wave ((0:ℚ):ℝ) (c.r%c.m) * ((liftCell c 0 (c.r%c.m)).primeDensity P:ℂ) = (c.primeDensity P:ℂ)
    rw [he, he',wave,Rat.cast_zero,zero_mul,e0,Complex.ofReal_one,one_mul,one_mul]
  intro v hv hn
  have hv' : v < c.m := by simpa using hv
  have hh : ¬ c.hits v := fun h => hn (Eq.trans (Nat.mod_eq_of_lt hv').symm h)
  change (c.indicator v:ℂ)*_*_ = _
  rw [show c.indicator v = 0 from ite_eq_right hh,Complex.ofReal_zero,zero_mul,zero_mul]

end
end Goldbach.Fourier
