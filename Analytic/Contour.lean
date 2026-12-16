import Analytic.LogDerivative
import OAI.NumberTheory.PrimeGaps.RieszDecay
import OAI.NumberTheory.DirichletL.ContinuationContour

/-! # Moving the Riesz inversion line across Re(s)=1

We use a pole-removed L-function, so the rectangular shift has no
residue. The main term comes separately from the explicit pole kernel.
-/

open OAI.LargePrimeGaps Complex Filter Set MeasureTheory
open scoped Topology

namespace Goldbach.Analytic
noncomputable section

lemma denom_lower {s : ℂ} (hs : leftLine ≤ s.re) :
    (1+|s.im|)^2 ≤ 9 * (‖s‖ * ‖s+1‖) := by
  have h := re_le_norm (s+1)
  have h' := abs_im_le_norm (s+1)
  simp only [add_re,one_re,add_im,one_im,add_zero] at h h'
  unfold leftLine at hs
  have ha : 1+|s.im| ≤ 3 * ‖s‖ := by linarith [re_le_norm s,abs_im_le_norm s]
  have hb : 1+|s.im| ≤ 3 * ‖s+1‖ := by linarith
  rw [sq]
  convert mul_le_mul ha hb (by positivity) (by positivity) using 1
  ring

lemma power_decay {q : ℕ} {t : ℝ} :
    Real.sqrt (height q t) ≤ 2 * Real.sqrt ((q:ℝ)+2) *
      ((1+|t|)^2 * decayMajorant t) := by
  have ht : 0 < 1+|t| := by positivity
  have hpow : (1+|t|)^2 * decayMajorant t = Real.sqrt (1+|t|) := by
    rw [decayMajorant, ← Real.rpow_natCast, ← Real.rpow_add ht, Real.sqrt_eq_rpow]
    norm_num
  rw [hpow,height,Real.sqrt_mul (by positivity),mul_assoc, mul_left_comm]
  have hrt : Real.sqrt (|t|+2) ≤ 2 * Real.sqrt (1+|t|) := by
    conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith [abs_nonneg t])
  linarith only [mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg ((q:ℝ)+2))]

theorem riesz_strip_bound (grh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, leftLine ≤ σ → σ ≤ rightLine →
      ‖logRiesz (poleRemovedL χ) ((σ:ℂ)+t*I)‖ ≤
        C * Real.sqrt ((q:ℝ)+2) * decayMajorant t := by
  obtain ⟨C,hc,h⟩ := log_derivative_bound grh
  refine ⟨18*C, by positivity, ?_⟩
  intro q _ χ hp σ t hl hr
  let z := (σ:ℂ)+t*I
  have hd := denom_lower (s:=z) (by simpa [z] using hl)
  have hi : z.im = t := by simp [z]
  rw [hi] at hd
  have hpos : 0 < ‖z‖ * ‖z+1‖ := by nlinarith [abs_nonneg t]
  have hb := h q χ hp σ t hl hr
  rw [logRiesz,norm_div,norm_mul]
  apply (div_le_iff₀ hpos).mpr
  rw [neg_div,norm_neg]
  refine hb.trans ((mul_le_mul_of_nonneg_left power_decay hc.le).trans ?_)
  have hm := decayMajorant_nonneg t
  linarith only [mul_le_mul_of_nonneg_left hd
    (show 0 ≤ C * 2 * Real.sqrt ((q:ℝ)+2) * decayMajorant t by positivity)]

lemma decay_limit : Tendsto decayMajorant atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 1 + |t|) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    exact Eventually.of_forall fun t => by dsimp; linarith [le_abs_self t]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).comp ht

/-- A strip lemma, independent of characters. -/
lemma shift {a b A : ℝ} (hab : a ≤ b) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f {s | a ≤ s.re ∧ s.re ≤ b})
    (hb : ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖f ((σ:ℂ)+t*I)‖ ≤ A * decayMajorant t) :
    (∫ t : ℝ, f ((a:ℂ)+t*I)) = ∫ t : ℝ, f ((b:ℂ)+t*I) := by
  have hi (σ : ℝ) (hσ : σ ∈ Icc a b) : Integrable (fun t : ℝ => f ((σ:ℂ)+t*I)) :=
    integrable_of_decay_bound
      (hf.continuousOn.comp_continuous (by fun_prop) (fun _ => by simpa using hσ)) (hb σ hσ)
  have hh (t : ℝ) : ‖∫ x : ℝ in a..b, f ((x:ℂ)+t*I)‖ ≤ A * decayMajorant t * |b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx =>
      hb x (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx) t)
  apply OAI.SevenEighths.Continuation.vertical_integral_eq_of_horizontal_vanish
    f hab hf (hi a ⟨le_rfl,hab⟩) (hi b ⟨hab,le_rfl⟩)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      (show Tendsto (fun t : ℝ => A * decayMajorant t * |b-a|) atTop (𝓝 0) from
        by simpa using (decay_limit.const_mul A).mul_const |b-a|)
    simpa [decayMajorant] using hh (-t)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hh
      (by simpa using (decay_limit.const_mul A).mul_const |b-a|)

lemma riesz_regular (grh : DirichletGRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : leftLine ≤ z.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) z := by
  have h : 1/2 < z.re := by unfold leftLine at hz; linarith
  have h₁ : z ≠ 0 := by intro he; rw [he,zero_re] at h; norm_num at h
  have h₂ : z+1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (pole_free grh _ _ h)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₁ h₂)

end
end Goldbach.Analytic
