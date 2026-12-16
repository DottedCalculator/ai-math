import Analytic.Progression.Rankin
import Goldbach.Progression.Exceptions
import Analytic.Sharp.Cover
import Goldbach.Sharp.Statement

/-! # The cutoffs in (1.7) and the short-progression estimate -/
namespace Goldbach.Progression
open Real Filter Finset Weights Sharp LongGapsBetweenPrimes
noncomputable section

def limit (x : ℝ) := exp (log x * log (log (log x)) / (2*log (log x)))
def boundary (x : ℝ) := ⌊limit x⌋₊
def tilt (x : ℝ) := 3*log (log x)/(2*log x)
def start (A : ℝ) (p : ℕ) (x : ℝ) := ⌊(log x)^A * log x^(p+4)⌋₊

def Condition (A ν : ℝ) (N : ℕ) :=
  let x := log N
  ∃ a : ℤ, ∃ b : ℕ, b.Coprime a.natAbs ∧ 1 ≤ b ∧ (b:ℝ) ≤ (log x)^A ∧
    (a.natAbs:ℝ) ≤ x*(log x)^A ∧
    (∑ r ∈ misses a b N (boundary x) ⌊Sharp.cost ν x⌋₊, 1/(r:ℝ)) ≤ A*log (log x)/log x

variable {D p b Y : ℕ} {x A ν : ℝ} {a : ℤ}

lemma boundary_ge (h : SizeData x D) : coverZ x ≤ boundary x := by
  have h₀ := h.log_pos
  have h₁ := h.logs₂
  have h₂ : 0 < log (log x) := by linarith
  have h₃ := log_nonneg h₁
  apply Nat.floor_mono
  apply exp_le_exp.mpr
  unfold coverLogZ
  exact div_le_div_of_nonneg_left (mul_nonneg h₀.le h₃) (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith [smoothScaleConstant_gt_ten]) h₂.le)

lemma tilt_small (h : SizeData x D) : 0 ≤ tilt x ∧ tilt x ≤ 1/2 := by
  have hl := h.log_pos
  have h₀ : 0 < log (log x) := zero_lt_one.trans_le h.logs₂
  unfold tilt
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [h.small])⟩

def TiltBound (x : ℝ) :=
  3*smoothEulerConstant*exp (tilt x*log (limit x)) + log (log x) ≤
    tilt x*(log x-log (limit x))

lemma eventual_tilt : ∀ᶠ x : ℝ in atTop, TiltBound x := by
  have h := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    h.eventually (eventually_gt_atTop 1),
    h.eventually (isLittleO_log_id_atTop.bound (show (0:ℝ)<1/3 by norm_num)),
    (tendsto_log_atTop.comp h).eventually (eventually_ge_atTop (48*smoothEulerConstant))]
    with x hl hl₂ h₃ he
  let y := log (log x)
  change 1 < y at hl₂
  change ‖log y‖ ≤ 1/3 * ‖y‖ at h₃
  change 48*smoothEulerConstant ≤ log y at he
  have hy := zero_lt_one.trans hl₂
  rw [norm_eq_abs,abs_of_pos (log_pos hl₂),norm_eq_abs,abs_of_pos hy] at h₃
  have h₁ : tilt x * log x = 3*y/2 := by unfold tilt y; field_simp
  have h₂ : tilt x * log (limit x) = 3/4 * log y := by
    unfold tilt limit
    rw [log_exp]
    change 3*y/(2*log x) * (log x*log y/(2*y)) = _
    field_simp
    ring
  have hb : 3*smoothEulerConstant * exp (3/4 * log y) ≤ y/4 := by
    have hh : 12*smoothEulerConstant ≤ exp (log y /4) := by
      linarith [add_one_le_exp (log y /4)]
    have hj := mul_le_mul_of_nonneg_right hh (exp_pos (3/4 * log y)).le
    rw [←exp_add,show log y/4 + 3/4 * log y = log y by ring,exp_log hy] at hj
    linarith
  unfold TiltBound
  rw [mul_sub,h₁,h₂]
  change _ + y ≤ _
  linarith

lemma start_bounds (hA : 1 ≤ A) (c : Cutoff p x) :
    2 ≤ start A p x ∧ 16 * (log x)^A * log x^(p+2) ≤ start A p x ∧
      log (start A p x) ≤ (A+p+4)*log (log x) := by
  have hl := c.logs
  have h₀ := c.logs_pos
  have h₁ : 1 ≤ log x := by linarith
  have h₂ := one_le_rpow h₁ (show 0 ≤ A by linarith)
  have h₃ := one_le_pow₀ h₁ (n:=p+2)
  let y := (log x)^A * log x^(p+2)
  have hy : 1 ≤ y := one_le_mul_of_one_le_of_one_le h₂ h₃
  have he := Nat.lt_floor_add_one ((log x)^A * log x^(p+4))
  change _ < (start A p x:ℝ)+1 at he
  rw [show p+4 = p+2+2 by omega,pow_add,←mul_assoc] at he
  have hu : 16 * y ≤ (start A p x:ℝ) := by
    have h : 144*y ≤ y * log x ^2 := by
      rw [mul_comm y]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    change y * log x ^2 < _ at he
    linarith
  have hs : (2:ℝ) ≤ start A p x := by linarith
  refine ⟨by exact_mod_cast hs,by rwa [mul_assoc],?_⟩
  apply (log_le_log (by linarith : (0:ℝ) < start A p x) (Nat.floor_le (by positivity))).trans
  rw [log_mul (by positivity) (by positivity),log_rpow h₀,log_pow]
  push_cast
  exact le_of_eq (by ring)

lemma size_bound (hA : 1 ≤ A) (c : Cutoff p x) (hb : (b:ℝ) ≤ (log x)^A)
    (ha : (a.natAbs:ℝ) ≤ x*(log x)^A) (hy : (Y:ℝ) ≤ 7*x*log x^2) :
    ∀ j ∈ range Y, size a b j ≤ start A p x * cut p x := by
  intro j hj
  have hl := c.logs_pos
  have hx := c.pos
  apply Nat.cast_le (α:=ℝ) |>.mp
  have hs : (size a b j:ℝ) ≤ (b:ℝ)*j+a.natAbs := by
    simpa only [size,term,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_add,Nat.cast_mul] using
      (Nat.cast_le (α:=ℝ)).mpr (Int.natAbs_sub_le ((b:ℤ)*j) a)
  rw [Nat.cast_mul]
  have h := (start_bounds hA c).2.1
  calc
    _ ≤ (log x)^A * (7*x*log x^2) + x*(log x)^A :=
      hs.trans (add_le_add (mul_le_mul hb
        ((Nat.cast_le.mpr (mem_range.mp hj).le).trans hy) (by positivity) (by positivity)) ha)
    _ ≤ (log x)^A * (7*x*log x^2) + x*(log x)^A * log x^2 := by
      apply add_le_add le_rfl
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [c.logs] : 1 ≤ log x))
    _ = (16 * (log x)^A * log x^(p+2)) * (Sharp.step p x/2) := by
      rw [pow_add,Sharp.step]
      field_simp
      ring
    _ ≤ _ := mul_le_mul h c.lower (by have := c.positive; positivity) (by positivity)

lemma start_ge (c : Cutoff p x) (hb : (b:ℝ) ≤ (log x)^A) :
    b ≤ start A p x := by
  apply Nat.le_floor
  exact hb.trans (le_mul_of_one_le_right (by have := c.logs_pos; positivity)
    (one_le_pow₀ (by linarith [c.logs])))

end
end Goldbach.Progression
