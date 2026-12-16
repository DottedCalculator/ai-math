import Analytic.Disk
import Goldbach.GRH
import OAI.NumberTheory.PrimeGaps.PrincipalGrowth

/-! # Uniform logarithmic derivative bounds assuming the zero-location theorem -/
open OAI.LargePrimeGaps Complex Metric

namespace Goldbach.Analytic
noncomputable section

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem pole_free (grh : DirichletGRH) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1/2 < s.re) : poleRemovedL χ s ≠ 0 := by
  by_cases h : s = 1
  · subst s; exact poleRemovedL_ne_zero χ (by simp)
  unfold poleRemovedL
  split
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (grh.nonzero _ hs (.inr h))
  exact grh.nonzero _ hs (.inr h)

lemma center_eq (t : ℝ) : center t = 1 + ((1/32:ℝ):ℂ) + I*t := by
  unfold center rightLine; push_cast; ring

lemma center_lower :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      1/(K*height q t) ≤ ‖poleRemovedL χ (center t)‖ := by
  obtain ⟨A,hA,H⟩ := character_line_bounds (by norm_num : (0:ℝ)<1/2) le_rfl
  refine ⟨2048*A,by linarith,?_⟩
  intro q _ χ t
  have hV := height_ge q t
  have hv : 0 < height q t := by linarith
  have ha : 0 < A := by linarith
  have H' : ∀ ψ : DirichletCharacter ℂ q, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ A * height q t := by
    intro ψ s hs h
    simpa [height,show (2:ℝ)*(1/2)=1 by norm_num] using (H q ψ t).1 s hs h
  have h := character_interior_lower χ hA hV (by norm_num : (0:ℝ)<1/32)
    (by norm_num) H'
  rw [← center_eq] at h
  have bound : (1:ℝ)/(2048*A*height q t) = (1/32)*((1/32)/(2*A*height q t)) := by
    field_simp; ring
  rw [bound]
  unfold poleRemovedL
  split
  · next ht =>
    subst χ
    have he : (center t - 1).re = 1/32 := by simp [center,rightLine]; norm_num
    have hn : 1/32 ≤ ‖center t - 1‖ := he ▸ re_le_norm _
    have hne : center t ≠ 1 := by intro h; rw [h, sub_self,zero_re] at he; norm_num at he
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hne,norm_mul]
    exact mul_le_mul hn h (by positivity) (norm_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) (by norm_num : (1:ℝ)/32 ≤ 1)).trans h

lemma disk_upper :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ t : ℝ, ∀ z ∈ ball (center t) (1/4),
        ‖poleRemovedL χ z‖ ≤ K * height q t ^ 2 := by
  obtain ⟨A,hA,h⟩ := LFunction_norm_small_power (by norm_num : (0:ℝ)<1/2) le_rfl
  obtain ⟨B,hB,h'⟩ := zetaRegular_bounds (by norm_num : (0:ℝ)<1/2) le_rfl
  refine ⟨4*A + (16*B + 1), by linarith, ?_⟩
  intro q _ χ hprim t z hz
  obtain ⟨hre,hn⟩ := disk_region t hz
  have ht : |t|+2 ≤ height q t := le_mul_of_one_le_left (by positivity)
    (by linarith [Nat.cast_nonneg (α:=ℝ) q])
  have hh := height_ge q t
  have he : (2:ℝ)*(1/2) = 1 := by norm_num
  unfold poleRemovedL
  split
  · next hχ =>
    subst χ
    have hq : q=1 := by simpa [DirichletCharacter.IsPrimitive,
      DirichletCharacter.conductor_one] using hprim.symm
    subst q
    rw [poleRemovedZeta_eq (by linarith)]
    have hb := (h' z (by linarith)).1
    rw [he,Real.rpow_one] at hb
    have hnorm : ‖z-1‖ ≤ 4 * height 1 t := by
      have := norm_sub_le z 1
      rw [norm_one] at this
      linarith
    have hB0 : 0 ≤ B := by linarith
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul]
    calc
      _ ≤ 4 * height 1 t * (B * (4 * height 1 t)) + 1 :=
        add_le_add_left (mul_le_mul hnorm (hb.trans (mul_le_mul_of_nonneg_left
          (by linarith) hB0)) (norm_nonneg _) (by linarith)) _
      _ ≤ _ := by nlinarith [mul_nonneg hA.le (sq_nonneg (height 1 t))]
  · next hχ =>
    have hb := h q χ hχ z (by linarith)
    rw [he,Real.rpow_one] at hb
    calc
      _ ≤ A * (((q:ℝ)+2) * (4*(|t|+2))) := hb.trans (by gcongr)
      _ = 4*A * height q t := by unfold height; ring
      _ ≤ (4*A+(16*B+1)) * height q t ^ 2 := by
        apply mul_le_mul (by linarith) (by nlinarith) (by linarith) (by linarith)

theorem log_derivative_bound (grh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, leftLine ≤ σ → σ ≤ rightLine →
        ‖logDeriv (poleRemovedL χ) ((σ:ℂ) + t*I)‖ ≤ C * Real.sqrt (height q t) := by
  obtain ⟨A,hA,hl⟩ := center_lower
  obtain ⟨B,hB,hu⟩ := disk_upper
  let K := max A B
  have hk : 1 ≤ K := hA.trans (le_max_left ..)
  refine ⟨64 * (2 * Real.log K + 7),by linarith [Real.log_nonneg hk],?_⟩
  intro q _ χ hp σ t hσ hσ'
  apply strip_log_bound hk (height_ge q t) (poleRemovedL_differentiable _) (pole_free grh χ)
    _ _ hσ hσ'
  · exact fun z hz => (hu q χ hp t z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  · have hv := height_ge q t
    apply le_trans _ (hl q χ t)
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith))

end
end Goldbach.Analytic
