import Analytic.Weights.Tuning
import Analytic.Weights.Setup
import Goldbach.Scales

/-! # The wheel, the loss function and the two expansion bounds -/

namespace Goldbach.Weights
open Real Filter Asymptotics _root_.Goldbach.Fourier
noncomputable section

/-- This bound is independent of the modulus A supplied by the frame. -/
def overhead (k : ℕ) (x : ℝ) := log 10000 + 2 * wheelLoss x + log x + capLog k x

lemma capLog_small (k : ℕ) : capLog k =o[atTop] (fun x : ℝ => x) := by
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((20*k+6:ℝ)/ε))] with x hx hh
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  rw [capLog,norm_eq_abs,abs_of_pos (by positivity),norm_eq_abs,abs_of_pos hx0,
    div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh) hx0.le]

lemma overhead_small (k : ℕ) : overhead k =o[atTop] (fun x : ℝ => x) := by
  have h : Tendsto (norm ∘ (fun x : ℝ => x)) atTop atTop :=
    tendsto_atTop_mono (fun x => le_trans (le_abs_self x) (Real.norm_eq_abs _).symm.le)
      tendsto_id
  have hc : (fun _ : ℝ => log 10000) =o[atTop] (fun x : ℝ => x) :=
    isLittleO_const_left.mpr (Or.inr h)
  exact ((hc.add (wheelLoss_small.const_mul_left 2)).add
    isLittleO_log_id_atTop).add (capLog_small k)

variable {x X Z : ℝ} {A k : ℕ}

lemma wheel_log_le (hx : 0 < x) (hA : 0 < A) (ha : (A:ℝ) ≤ x^4) :
    log (wheel x A) ≤ 2 * wheelLoss x := by
  have hpr := primorial_pos (screen x)
  have he : (primorial (screen x):ℝ) ≤ (4:ℝ)^(screen x) := by
    exact_mod_cast primorial_le_four_pow (screen x)
  have hlog := log_le_log (by positivity) he
  rw [Real.log_pow] at hlog
  have hl := log_le_log (by positivity) ha
  rw [log_pow] at hl
  push_cast at hl
  rw [wheel,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),wheelLoss]
  have hh : (screen x:ℝ) * log 4 ≤ (x / log x ^ 2) * 4 :=
    mul_le_mul (screen_upper hx.le) (log_le_self (by norm_num)) (log_nonneg (by norm_num))
      (by positivity)
  linarith [show 0 ≤ x / log x ^ 2 by positivity]

structure Wide (k : ℕ) (x : ℝ) : Prop where
  huge : 1000 ≤ x
  logx : 12 ≤ log x
  kle : (k:ℝ) ≤ x
  tiny : 2 * log x ^ 2 ≤ x
  cut : log x/2 ≤ log (screen x)
  room : overhead k x ≤ quota*x
  gap : 2 ≤ quota*x

theorem eventually_wide (k : ℕ) : ∀ᶠ x : ℝ in atTop, Wide k x := by
  filter_upwards [eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (k:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 12),
    (isLittleO_pow_log_id_atTop (n:=2)).bound (show (0:ℝ)<1/2 by norm_num),
    tendsto_log_atTop.eventually
      (isLittleO_log_id_atTop.bound (show (0:ℝ)<1/8 by norm_num)),
    (overhead_small k).bound quota_pos,eventually_ge_atTop (2/quota)]
    with x hx hk hl ht hs ho hq
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < log x := by linarith
  rw [id_eq,norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_eq_abs,abs_of_pos hx0] at ht
  rw [id_eq,norm_eq_abs,norm_eq_abs,abs_of_pos hl0] at hs
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos hx0] at ho
  have ht' : 2 * log x ^ 2 ≤ x := by linarith
  exact ⟨hx,hl,hk,ht',screen_log hx0 hl (by linarith [le_abs_self (log (log x))]) ht',
    (le_abs_self _).trans ho,by linarith [(div_le_iff₀ quota_pos).mp hq]⟩

lemma scale_log (hx : 0 < X) : scale X = exp (64 * (quota * log X)) := by
  rw [scale,rpow_def_of_pos hx,quota]
  congr 1
  ring

namespace Wide
variable (w : Wide k x)
include w

lemma pos : 0 < x := by linarith [w.huge]
lemma logs : 0 < log x := by linarith [w.logx]
lemma h₀ : x * log x ≤ x^4 := by
  have ht : x^2 ≤ x^4 := pow_le_pow_right₀ (by linarith [w.huge]) (by decide)
  exact (mul_le_mul_of_nonneg_left (log_le_self w.pos.le) w.pos.le).trans
    (by rw [←sq]; exact ht)

lemma allowance (hA : 0 < A) (ha : (A:ℝ) ≤ x^4) :
    10000 * (wheel x A:ℝ) * x * exp (capLog k x) ≤ exp (overhead k x) := by
  have hp : 0 < (wheel x A:ℝ) := by exact_mod_cast Nat.mul_pos hA (primorial_pos _)
  have hh := (log_le_iff_le_exp hp).mp (wheel_log_le w.pos hA ha)
  rw [overhead,exp_add,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<10000),exp_log w.pos]
  have := w.pos
  gcongr

lemma raw_room (hA : 0 < A) (ha : (A:ℝ) ≤ x^4) :
    10000 * (wheel x A:ℝ) * x ≤ exp (quota*x) := by
  have := w.logs
  have := w.pos
  have he : 1 ≤ exp (capLog k x) := one_le_exp (by unfold capLog; positivity)
  exact (le_mul_of_one_le_right (by positivity) he).trans
    ((w.allowance hA ha).trans (exp_le_exp.mpr w.room))

lemma mod_bound (hA : 0 < A) (ha : (A:ℝ) ≤ x^4) :
    (wheel x A:ℝ) * exp (4*(quota*x)) ≤ exp (64*(quota*x)) := by
  have h : (wheel x A:ℝ) ≤ exp (quota*x) := by
    apply le_trans _ (w.raw_room hA ha)
    nlinarith [w.huge,Nat.cast_nonneg (α:=ℝ) (wheel x A)]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith [w.gap]

lemma cost_bound (hA : 0 < A) (ha : (A:ℝ) ≤ x^4) :
    8*(1+x)*exp (12*(quota*x)+2) ≤ exp (64*(quota*x)) := by
  have hw : 1 ≤ (wheel x A:ℝ) := by
    exact_mod_cast (show 1 ≤ wheel x A from Nat.mul_pos hA (primorial_pos _))
  have h : 8*(1+x) ≤ exp (quota*x) := by
    apply le_trans _ (w.raw_room hA ha)
    nlinarith [w.huge]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith [w.gap]

lemma farther {p : ℕ} (h : x^40 < (p:ℝ)) : 4*x^4 < (p:ℝ) := by
  have hx1 : 1 ≤ x := by linarith [w.huge]
  apply lt_of_le_of_lt _ h
  calc
    _ ≤ x*x^4 := mul_le_mul_of_nonneg_right (by linarith [w.huge]) (by positivity)
    _ = x^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx1 (by decide)

end Wide
end
end Goldbach.Weights
