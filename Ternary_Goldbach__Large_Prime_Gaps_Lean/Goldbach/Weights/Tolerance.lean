import Goldbach.Scales

/-! # Denominator interpolation for the missed terms -/

namespace Goldbach.Weights
open Real Filter
noncomputable section

def Tolerable (x η : ℝ) : Prop :=
  ∀ d : ℝ, Real.sqrt x ≤ d →
    8 * (2 * d^(-(4/5:ℝ)) + min (4/x^19) (x*(2*d^(-(4/5:ℝ))))) ≤ η * (d^(-(1/4:ℝ)))^2

lemma tolerance_bound {x d : ℝ} (hx : 1 ≤ x) (hd : sqrt x ≤ d) :
    8 * (2 * d^(-(4/5:ℝ)) + min (4/x^19) (x*(2*d^(-(4/5:ℝ))))) ≤
      (48 * x^(-(3/20:ℝ))) * (d^(-(1/4:ℝ)))^2 := by
  have hx0 := zero_lt_one.trans_le hx
  have hd0 := (sqrt_pos.mpr hx0).trans_le hd
  have h1 : d^(-(3/10:ℝ)) ≤ x^(-(3/20:ℝ)) := by
    apply (rpow_le_rpow_of_nonpos (sqrt_pos.mpr hx0) hd (by norm_num : -(3/10:ℝ) ≤ 0)).trans_eq
    rw [sqrt_eq_rpow,←rpow_mul hx0.le]; norm_num
  have h2 : d^(-(4/5:ℝ)) = d^(-(3/10:ℝ)) * d^(-(1/2:ℝ)) := by
    rw [←rpow_add hd0]; norm_num
  have h3 : (d^(-(1/4:ℝ)))^2 = d^(-(1/2:ℝ)) := by
    rw [sq,←rpow_add hd0]; norm_num
  have h4 : min (4/x^19) (x*(2*d^(-(4/5:ℝ)))) ≤
      4*x^(-(3/20:ℝ)) * d^(-(1/2:ℝ)) := by
    rcases le_total d (x^10) with h | h
    · apply (min_le_left ..).trans
      have hs : (x^10)^(-(1/2:ℝ)) ≤ d^(-(1/2:ℝ)) := rpow_le_rpow_of_nonpos hd0 h (by norm_num)
      apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*x^(-(3/20:ℝ))))
      rw [← Real.rpow_natCast_mul hx0.le, mul_assoc,←rpow_add hx0,div_eq_mul_inv,
        ← Real.rpow_natCast x 19,← Real.rpow_neg hx0.le]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num)
    apply (min_le_right ..).trans
    rw [h2]
    have hs : d^(-(3/10:ℝ)) ≤ (x^10)^(-(3/10:ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
    have ht : x * d^(-(3/10:ℝ)) ≤ x^(-(3/20:ℝ)) := by
      apply (mul_le_mul_of_nonneg_left hs hx0.le).trans
      rw [← Real.rpow_natCast_mul hx0.le]
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    apply le_trans (b := 4 * (x * d^(-(3/10:ℝ))) * d^(-(1/2:ℝ)))
    · have hh : 0 ≤ x * d^(-(3/10:ℝ)) * d^(-(1/2:ℝ)) := by positivity
      linarith only [hh]
    gcongr
  rw [h3]
  linarith only [h4, show 2 * d^(-(4/5:ℝ)) ≤
      2 * (x^(-(3/20:ℝ)) * d^(-(1/2:ℝ))) by rw [h2]; gcongr]

theorem eventually_tolerable {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, Tolerable x η := by
  have h : Tendsto (fun x : ℝ => 48 * x^(-(3/20:ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/20 by norm_num)).const_mul 48
  filter_upwards [h.eventually (gt_mem_nhds hη),eventually_ge_atTop (1:ℝ)] with x he hx d hd
  exact (tolerance_bound hx hd).trans (mul_le_mul_of_nonneg_right (le_of_lt he) (sq_nonneg _))

end
end Goldbach.Weights
