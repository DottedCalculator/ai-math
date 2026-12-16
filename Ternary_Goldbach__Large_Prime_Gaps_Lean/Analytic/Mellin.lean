import Analytic.Contour

/-! # A power saving for Riesz-smoothed primitive character sums -/
open OAI.LargePrimeGaps Complex Filter Set MeasureTheory
open scoped Topology

namespace Goldbach.Analytic
noncomputable section

def transform (x : ℝ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((1/x:ℝ):ℂ)^(-s) * f s

lemma transform_norm {x : ℝ} (hx : 0 < x) (f : ℂ → ℂ) (σ t : ℝ) :
    ‖transform x f ((σ:ℂ)+t*I)‖ = x^σ * ‖f ((σ:ℂ)+t*I)‖ := by
  rw [transform, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx)]
  simp [one_div, Real.inv_rpow hx.le,Real.rpow_neg hx.le]

lemma lines : leftLine ≤ rightLine := by norm_num [leftLine,rightLine]

lemma mellin_bound {f : ℂ → ℂ} {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x)
    (hf : ∀ z : ℂ, leftLine ≤ z.re → AnalyticAt ℂ f z)
    (hb : ∀ σ t : ℝ, leftLine ≤ σ → σ ≤ rightLine →
      ‖f ((σ:ℂ)+t*I)‖ ≤ A * decayMajorant t) :
    ‖mellinInv rightLine f (1/x)‖ ≤
      |1/(2*Real.pi)| * x^leftLine * A * (∫ t, decayMajorant t) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hd : DifferentiableOn ℂ (transform x f) {z | leftLine ≤ z.re ∧ z.re ≤ rightLine} := by
    intro z hz
    have hne : ((1/x:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact (((differentiableAt_id.neg).const_cpow (.inl hne)).mul
      (hf z hz.1).differentiableAt).differentiableWithinAt
  have hfix (σ : ℝ) (hs : σ ∈ Icc leftLine rightLine) (t : ℝ) :
      ‖transform x f ((σ:ℂ)+t*I)‖ ≤ x^σ * A * decayMajorant t := by
    rw [transform_norm hx0,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb σ t hs.1 hs.2) (by positivity)
  have hrect : ∀ σ ∈ Icc leftLine rightLine, ∀ t : ℝ,
      ‖transform x f ((σ:ℂ)+t*I)‖ ≤ x^rightLine * A * decayMajorant t := by
    intro σ hs t
    have := decayMajorant_nonneg t
    exact (hfix _ hs t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hs.2) hA) this)
  have hcont : Continuous (fun t : ℝ => transform x f ((leftLine:ℂ)+t*I)) :=
    hd.continuousOn.comp_continuous (by fun_prop) (by intro t; simpa using lines)
  let a := |1 / (2 * Real.pi)|
  change ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, transform x f ((rightLine:ℂ)+t*I))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, ←shift lines _ hd hrect]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_norm_le_of_decay_bound hcont (hfix _ ⟨le_rfl,lines⟩)))
    (abs_nonneg _)).trans_eq ?_
  ring

/-- The main term is treated separately for the principal character.
The constant is independent of the level, character and endpoint. -/
theorem primitive_riesz (grh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1 ≤ x →
       ‖rieszSum (primeCoefficients χ) x - characterMain χ*(x:ℂ)/2‖ ≤
         C * Real.sqrt ((q:ℝ)+2) * x^leftLine + 1 := by
  obtain ⟨C,hC,hb⟩ := riesz_strip_bound grh
  let J := ∫ t, decayMajorant t
  let u := |1/(2*Real.pi)|
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u*C*(|J|+1),by positivity,?_⟩
  intro q _ χ hp x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have he := primeRiesz_mellinInv χ hp (show 1 < rightLine by norm_num [rightLine])
    (by norm_num [rightLine]) hx0
  rw [poleRieszKernel_inv hx] at he
  have hsplit : rieszSum (primeCoefficients χ) x - characterMain χ*(x:ℂ)/2 =
      mellinInv rightLine (logRiesz (poleRemovedL χ)) (1/x) +
      characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (mellin_bound (by positivity) hx (fun _ hz => riesz_regular grh χ hz)
      (hb q χ hp)).trans
    have ht : J ≤ |J| + 1 := by linarith [le_abs_self J]
    calc
      _ ≤ u * x^leftLine * (C * Real.sqrt ((q:ℝ)+2)) * (|J|+1) :=
        mul_le_mul_of_nonneg_left ht (by unfold u; positivity)
      _ = _ := by ring
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |-1+1/(2*x)| ≤ 1 := by
    have h1 : 0 ≤ 1/(2*x) := by positivity
    have h2 : 1/(2*x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [abs_le]; constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end
end Goldbach.Analytic
