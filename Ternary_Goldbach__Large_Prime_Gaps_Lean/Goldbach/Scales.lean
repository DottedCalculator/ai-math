import Goldbach.Statement

/-! Elementary estimates for the scales used in the paper. -/

namespace Goldbach
open Real Filter Asymptotics
noncomputable section

lemma large_logs : ∀ᶠ X : ℝ in atTop, 1 ≤ log X ∧ 1 ≤ log (log X) ∧
    1 ≤ log (log (log X)) ∧ 1 ≤ log (log (log (log X))) := by
  have h := tendsto_log_atTop
  have h2 := h.comp h
  have h3 := h.comp h2
  exact (h.eventually (eventually_ge_atTop _)).and
    ((h2.eventually (eventually_ge_atTop _)).and
      ((h3.eventually (eventually_ge_atTop _)).and ((h.comp h3).eventually (eventually_ge_atTop _))))

theorem tendsto_H : Tendsto H atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_log_atTop
  filter_upwards [large_logs] with X hx
  obtain ⟨hx,hl,hll,hlll⟩ := hx
  change log X ≤ log X * log (log X)^2 * log (log (log (log X))) / log (log (log X))^2
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hlll)
  gcongr _ * ?_ ^ 2
  exact log_le_self (by linarith)

theorem tendsto_H₀ : Tendsto H₀ atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_log_atTop
  filter_upwards [large_logs] with X hx
  exact le_mul_of_one_le_right (le_trans zero_le_one hx.1) hx.2.1

lemma H_upper : ∀ᶠ X : ℝ in atTop, H X ≤ log X ^ 4 := by
  filter_upwards [large_logs] with X hx
  obtain ⟨hx,hl,hll,hlll⟩ := hx
  have h1 : log (log X) ≤ log X := log_le_self (by linarith)
  have h2 : log (log (log X)) ≤ log X := (log_le_self (by linarith)).trans h1
  have h3 : log (log (log (log X))) ≤ log X := (log_le_self (by linarith)).trans h2
  unfold H
  dsimp
  refine le_trans (div_le_self (by positivity) (one_le_pow₀ hll)) ?_
  calc
    _ ≤ log X * log X ^ 2 * log X := by gcongr
    _ = _ := by ring

theorem H_sublinear : H =o[atTop] (fun X : ℝ => X) := by
  have h : (fun X : ℝ => log X ^ 4) =o[atTop] (fun X : ℝ => X) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (4 : ℕ) (show (0:ℝ)<1 by norm_num))
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [H_upper,tendsto_H.eventually (eventually_ge_atTop 0),h.bound hc] with X hu hp hb
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  exact (hu.trans (le_abs_self _)).trans hb

/-- If the logarithm of a loss is negligible compared with log X then
dividing X by that loss still leaves at least X^(1-ε) for every ε > 0. -/
theorem nearLinear_of_log_loss {L : ℝ → ℝ} (hL : L =o[atTop] log) :
    NearLinear (fun X => X / exp (L X)) := by
  intro ε hε
  filter_upwards [hL.bound hε, eventually_ge_atTop (1 : ℝ)] with X hl hx
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hx)] at hl
  have hLX := (le_abs_self _).trans hl
  have hpos : 0 < X := by linarith
  rw [rpow_def_of_pos hpos, le_div_iff₀ (exp_pos _), ← exp_add]
  exact (exp_le_exp.mpr (show log X * (1-ε) + L X ≤ log X by linarith)).trans_eq (exp_log hpos)

end
end Goldbach
