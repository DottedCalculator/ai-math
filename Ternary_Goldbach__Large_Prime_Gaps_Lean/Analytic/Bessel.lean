import Analytic.Residual
import Analytic.RationalSchur
import Goldbach.Sieve

/-!
# Uniform restriction of two sparse row measures to the rational spectrum

Only a power bound on the individual Fourier coefficients of the majorant
is required. We do not assume bounds on the coefficients after selecting
the successful starts.
-/
namespace Goldbach.Fourier
open Finset Real ComplexConjugate OAI.Problem337.MinorArc
noncomputable section

def regular (μ : Mass) (Q : ℕ) (Z C : ℝ) : Prop :=
  ∀ r : ℚ, (r.den:ℝ) ≤ Z^32 →
    ‖μ.amp (wave ((r:ℝ)/Q))‖ ≤ C * (r.den:ℝ)^(-(4/5:ℝ))

def factor (r : ℚ) := (r.den:ℝ)^(-(1/4:ℝ))
def testWave (Q : ℕ) (r : ℚ) (x : ℕ) := (factor r:ℂ) * wave ((r:ℝ)/Q) x

lemma factor_pos (r : ℚ) : 0 < factor r :=
  Real.rpow_pos_of_pos (by exact_mod_cast r.den_pos) _

lemma testGram (μ : Mass) (Q : ℕ) (r s : ℚ) :
    μ.gram (testWave Q) r s =
      factor r * factor s * ‖μ.amp (wave (((r-s:ℚ):ℝ)/Q))‖ := by
  have he (x : ℕ) : testWave Q r x * conj (testWave Q s x) =
      ((factor r * factor s:ℝ):ℂ) * wave (((r-s:ℚ):ℝ)/Q) x := by
    simp only [testWave,wave,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,
      Rat.cast_sub,sub_div,sub_mul,e_sub]
    ring
  unfold Mass.gram
  simp_rw [he]
  rw [Mass.amp_mul_left,norm_mul,Complex.norm_of_nonneg
    (mul_nonneg (factor_pos _).le (factor_pos _).le)]

def nonzero (Z : ℝ) := (centers Z).erase 0

lemma entries_bound {μ : Mass} {Q : ℕ} {Z C : ℝ} (hc : regular μ Q Z C)
    {r s : ℚ} (hr : r ∈ nonzero Z) (hs : s ∈ nonzero Z) :
    μ.gram (testWave Q) r s * (1/(s.den:ℝ)) ≤
      C * factor r * Rational.entry r s := by
  have h := Nat.le_of_dvd (Nat.mul_pos r.den_pos s.den_pos) (Rat.sub_den_dvd r s)
  have hd : ((r-s).den:ℝ) ≤ Z^32 := by
    apply (Nat.cast_le.mpr h).trans
    rw [Nat.cast_mul]
    exact (mul_le_mul (den_le (mem_erase.mp hr).2) (den_le (mem_erase.mp hs).2)
      (by positivity) (by positivity)).trans_eq (by ring)
  have he : 0 < (s.den:ℝ) := by exact_mod_cast s.den_pos
  rw [testGram]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc (r-s) hd)
    (mul_nonneg (factor_pos r).le (factor_pos s).le)) (by positivity)).trans_eq ?_
  unfold Rational.entry factor
  rw [show -(5/4:ℝ) = -(1/4:ℝ)-1 by norm_num, Real.rpow_sub_one he.ne']
  ring

def RowConstant (K : ℝ) : Prop :=
  0 < K ∧ ∀ (r : ℚ) (I : Finset ℚ), (∀ s ∈ I, s ∈ Set.Ico (0:ℚ) 1) →
    ∑ s ∈ I, Rational.entry r s ≤ K * (r.den:ℝ)^(-(3/4:ℝ))

lemma rowConstant_exists : ∃ K, RowConstant K := Rational.row_bound

theorem energy_bound {μ f : Mass} {Q k : ℕ} {Z C K : ℝ}
    (hk : RowConstant K) (hc : 0 < C) (hd : regular μ Q Z C) (ht : TestMass f μ k) :
    f.energy (nonzero Z) (testWave Q) ≤ (k:ℝ)^3 * (C*K) := by
  apply Mass.bessel ht.prob ht.dom (by positivity) (mul_pos hc hk.1).le
    (fun r => 1/(r.den:ℝ)) (fun r _ => by have := r.den_pos; positivity)
  intro r hr
  have hl := hk.2 r (nonzero Z) (fun s hs => (mem_normalizedCenters.mp (mem_erase.mp hs).2).1)
  have hr' : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  calc
    _ ≤ ∑ s ∈ nonzero Z, C * factor r * Rational.entry r s :=
      sum_le_sum fun _ hs => entries_bound hd hr hs
    _ ≤ C * factor r * (K * (r.den:ℝ)^(-(3/4:ℝ))) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hl (mul_pos hc (factor_pos r)).le
    _ = _ := by
      unfold factor
      rw [show 1/(r.den:ℝ) = (r.den:ℝ)^(-(1/4:ℝ)) * (r.den:ℝ)^(-(3/4:ℝ)) by
        rw [← rpow_add hr']; norm_num; rw [Real.rpow_neg hr'.le, Real.rpow_one]]
      ring

def principalError (P : Line) (W : SievePoly) (Z : ℝ) (N : ℕ) : Packet where
  ι := ℚ
  I := nonzero Z
  left := testWave P.Q
  right := testWave P.Q
  a r := coeff P W r * e ((r:ℝ)/P.Q * ((P.A:ℝ)-N)) / (factor r:ℂ)^2

def cheap (P : Line) (W : SievePoly) (Z η : ℝ) : Prop :=
  ∀ r ∈ nonzero Z, ‖coeff P W r‖ ≤ η * factor r ^ 2

lemma major_budget {μ ν f g : Mass} {k N : ℕ} {P : Line} {W : SievePoly} {Z K C η : ℝ}
    (hk : RowConstant K) (hc : 0 < C) (hμ : regular μ P.Q Z C)
    (hν : regular ν P.Q Z C) (hf : TestMass f μ k) (hg : TestMass g ν k)
    (hη : 0 ≤ η) (hb : η * ((k:ℝ)^3 * (C*K)) ≤ 1/8)
    (h : cheap P W Z η) :
    (principalError P W Z N).Budget f g (1/8) := by
  refine Packet.budget_of_bounds _ hη ?_ (energy_bound hk hc hμ hf) (energy_bound hk hc hν hg) ?_
  · dsimp only [principalError]
    intro r hr
    rw [norm_div,norm_mul,norm_e,mul_one,norm_pow,Complex.norm_of_nonneg (factor_pos _).le]
    exact (div_le_iff₀ (pow_pos (factor_pos _) 2)).mpr (h r hr)
  linarith only [hb]

lemma major_value {X Z : ℝ} (M : Margins X Z) {x y t N : ℕ} {P : Line}
    (hs : P.val t + x + y = N) (W : SievePoly) :
    (model P W Z t).re = W.main P + (principalError P W Z N).value x y := by
  have h0 : (0:ℚ) ∈ centers Z := by
    apply mem_normalizedCenters.mpr
    exact ⟨⟨le_rfl,zero_lt_one⟩,by simpa [maxDen] using
      (Nat.le_floor (show ((1:ℕ):ℝ) ≤ Z^16 by simpa using one_le_pow₀ (n:=16) M.Z1))⟩
  rw [model,←add_sum_erase _ _ h0,Complex.add_re,coeff_zero,wave,Rat.cast_zero,neg_zero,
    zero_mul,e0,mul_one,Complex.ofReal_re]
  congr 1
  apply congrArg Complex.re
  apply sum_congr (show (centers Z).erase 0 = nonzero Z from rfl)
  intro r _
  have he : (P.A:ℝ)+P.Q*t+x+y=N := by exact_mod_cast hs
  have hq : (P.Q:ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have hw : -(r:ℝ)*t = (r:ℝ)/P.Q * ((P.A:ℝ)-N) + (r:ℝ)/P.Q*x + (r:ℝ)/P.Q*y := by
    rw [←he]; field_simp; ring
  have hfr : (factor r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos r).ne'
  simp only [principalError,testWave,wave,hw,e_add]
  field_simp

end
end Goldbach.Fourier
