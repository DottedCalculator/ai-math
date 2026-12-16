import Goldbach.Progression.Divisors
import Analytic.Weights.Harmonic

/-! # Smooth values of bj − a, uniformly in the progression -/
namespace Goldbach.Progression
open Finset Real Triple LongGapsBetweenPrimes
noncomputable section
open Classical

variable {x T s : ℝ} {t Y b : ℕ} {a : ℤ} {S : Finset ℕ}

lemma geometric (hx : 1 < x) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (Y : ℕ) :
    (∑ i : Fin Y, increment (x^s) i.val / x^i.val) * (1-x^(-(1:ℝ)))⁻¹ ≤
      (1-x^(-(1-s)))⁻¹ := by
  have hx₀ := zero_lt_one.trans hx
  have ha : 1 ≤ x^s := Real.one_le_rpow hx.le hs
  have ha' : x^s < x := (Real.rpow_lt_rpow_of_exponent_lt hx
    (by linarith : s < 1)).trans_eq (Real.rpow_one _)
  have hd : 0 < 1-x^s/x := sub_pos.mpr ((div_lt_one hx₀).mpr ha')
  have he : 0 < 1-x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  rw [Real.rpow_neg_one,show -(1-s) = s-1 by ring,Real.rpow_sub hx₀,Real.rpow_one,
    Fin.sum_univ_eq_sum_range (fun i => increment (x^s) i / x^i)]
  cases Y with
  | zero => rw [sum_range_zero,zero_mul]; positivity
  | succ n =>
    have h₁ : ∑ i ∈ range n, (x^s/x)^i ≤ 1/(1-x^s/x) := by
      rw [le_div_iff₀ hd,geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)
    have h₂ : (∑ i ∈ range n, increment (x^s) (i+1) / x^(i+1)) =
        ((x^s-1)/x) * ∑ i ∈ range n, (x^s/x)^i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [increment,pow_succ,pow_succ,div_pow]
      field_simp
    rw [sum_range_succ',h₂,increment,pow_zero,div_one]
    apply le_trans (b:=(((x^s-1)/x)*(1/(1-x^s/x))+1)*(1-x⁻¹)⁻¹)
    · have hh := sub_nonneg.mpr ha
      gcongr
    apply le_of_eq
    field_simp [(sub_pos.mpr ha').ne',(sub_pos.mpr hx).ne']
    ring

lemma mean_bound (ht : 2 ≤ t) (hT : (t:ℝ) ≤ T) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (Y : ℕ) :
    mean t Y s ≤ exp (3*smoothEulerConstant*exp (s*log T)) := by
  apply le_of_mul_le_mul_left _ (eulerProduct_pos t (by norm_num : (0:ℝ) < 1))
  apply le_trans _ (eulerProduct_left_bound ht hT hs hs')
  rw [mul_comm,mean,eulerProduct,←prod_mul_distrib,eulerProduct]
  apply prod_le_prod₀
  · intro p hp
    have h : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    rw [Real.rpow_neg_one]
    apply mul_nonneg _ (inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le))
    exact sum_nonneg fun _ _ => div_nonneg (inc_nonneg (one_le_rpow h.le hs) _) (by positivity)
  exact fun p hp => geometric (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) hs hs' Y

theorem smooth_count (hc : b.Coprime a.natAbs) (hY : x ≤ Y) (hx : 1 < x)
    (ht : 2 ≤ t) (hT : (t:ℝ) ≤ T) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hcost : 3*smoothEulerConstant*exp (s*log T) + log (log x) ≤ s*(log x-log T))
    (hS : S ⊆ range Y) (h : ∀ j ∈ S, (Y:ℝ)/t ≤ size a b j ∧ SmoothAt t (size a b j)) :
    (S.card:ℝ) ≤ 2*Y/log x := by
  have hp := zero_lt_one.trans hx
  have hy := hp.trans_le hY
  have htp : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have htp' : 0 < (t:ℝ) := by linarith
  have hT' := htp'.trans_le hT
  have aux (j : ℕ) (hj : j ∈ S) :=
    part (Nat.cast_pos.mp hy) htp (h j hj).1 (h j hj).2
  choose! d hd using aux
  have he (j : ℕ) (hj : j ∈ S) : SmoothAt t (d j) :=
    fun r hr h' => (h _ hj).2 _ hr (h'.trans (hd _ hj).2.2.1)
  have hu := smooth_moment hs hc hS d (fun j hj =>
    ⟨(hd j hj).1,(hd j hj).2.1,(hd j hj).2.2.1,he j hj⟩)
  have h₁ : (S.card:ℝ)*(x/T)^s ≤ ∑ j ∈ S, (d j:ℝ)^s := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun j hj => Real.rpow_le_rpow (by positivity) ?_ hs
    exact ((div_le_div_of_nonneg_right hY hT'.le).trans
      (div_le_div_of_nonneg_left hy.le htp' hT)).trans (hd j hj).2.2.2
  have hl := log_pos hx
  have h₂ : exp (3*smoothEulerConstant*exp (s*log T)) * log x ≤ (x/T)^s := by
    rw [←exp_log hl,←exp_add,Real.rpow_def_of_pos (by positivity),log_div hp.ne' hT'.ne']
    apply exp_le_exp.mpr
    linarith
  rw [le_div_iff₀ hl]
  apply le_of_mul_le_mul_right _ (show 0 < (x/T)^s by positivity)
  calc
    _ = (S.card:ℝ)*(x/T)^s*log x := by ring
    _ ≤ (2*Y*exp (3*smoothEulerConstant*exp (s*log T)))*log x :=
      mul_le_mul_of_nonneg_right (h₁.trans (hu.trans
        (mul_le_mul_of_nonneg_left (mean_bound ht hT hs hs' _) (by positivity)))) hl.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end
end Goldbach.Progression
