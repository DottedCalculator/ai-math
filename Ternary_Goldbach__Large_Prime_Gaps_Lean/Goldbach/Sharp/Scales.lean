import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A variable pre-sieving cutoff

Fix p before choosing x = log X. The cutoff x/(log x)^p still has
logarithm comparable to log x, even when p is large.
-/
namespace Goldbach.Sharp
open Real Filter Asymptotics
noncomputable section

def step (p : ℕ) (x : ℝ) := x/log x^p
def cut (p : ℕ) (x : ℝ) := ⌊step p x⌋₊
def wheel (p : ℕ) (x : ℝ) (A : ℕ) := A * primorial (cut p x)

variable {p : ℕ} {x : ℝ}

lemma step_dominates (p : ℕ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ x : ℝ in atTop, C * log x ≤ step p x := by
  filter_upwards [(isLittleO_pow_log_id_atTop (n:=p+1)).bound (one_div_pos.mpr hc),
    eventually_gt_atTop (1:ℝ)] with x h hx
  have hl := log_pos hx
  have hx0 : 0 < x := by linarith
  rw [norm_eq_abs,abs_of_pos (by positivity),id_eq,norm_eq_abs,abs_of_pos hx0,
    one_div,inv_mul_eq_div,le_div_iff₀ hc,pow_succ] at h
  rw [step,le_div_iff₀ (by positivity)]
  linarith only [h]

lemma step_top (p : ℕ) : Tendsto (step p) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_log_atTop
  filter_upwards [step_dominates p (show (0:ℝ)<1 by norm_num)] with x hx
  simpa only [one_mul] using hx

lemma cut_top (p : ℕ) : Tendsto (fun x => (cut p x:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [(step_top p).eventually (eventually_ge_atTop (c+1))] with x h
  unfold cut
  linarith [Nat.lt_floor_add_one (step p x)]

structure Cutoff (p : ℕ) (x : ℝ) : Prop where
  order : 2 ≤ p
  pos : 0 < x
  logs : 12 ≤ log x
  upper : log x ≤ step p x
  lower : step p x/2 ≤ cut p x
  height : log x / 2 ≤ log (cut p x)

theorem eventual_cutoff (hp : 2 ≤ p) : ∀ᶠ x : ℝ in atTop, Cutoff p x := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 12),
    step_dominates p zero_lt_one,tendsto_log_atTop.eventually
      (isLittleO_log_id_atTop.bound (show 0 < 1/(4*(p:ℝ)) by positivity))] with x hx hl hs he
  rw [one_mul] at hs
  have hx0 : 0 < x := by linarith
  have hl0 := log_pos hx
  have ht : 0 < step p x := hl0.trans_le hs
  have hlow : step p x/2 ≤ cut p x := by
    unfold cut
    linarith [Nat.lt_floor_add_one (step p x)]
  refine ⟨hp,hx0,hl,hs,hlow,?_⟩
  rw [norm_eq_abs,id_eq,norm_eq_abs,abs_of_pos hl0,one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at he
  apply le_trans _ (log_le_log (by positivity) hlow)
  rw [log_div ht.ne' (by norm_num),step,log_div hx0.ne' (by positivity),log_pow]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_le_mul_of_nonneg_right (le_abs_self (log (log x))) hp0.le]

namespace Cutoff
variable (h : Cutoff p x)
include h

lemma logs_pos : 0 < log x := by linarith [h.logs]
lemma big : 12 ≤ step p x := h.logs.trans h.upper
lemma positive : 0 < step p x := by linarith [h.big]
lemma nonzero : 0 < cut p x := Nat.floor_pos.mpr (by linarith [h.big])
lemma cut_le : (cut p x:ℝ) ≤ step p x := Nat.floor_le h.positive.le
lemma small : (cut p x:ℝ) ≤ x := h.cut_le.trans
  (div_le_self h.pos.le (one_le_pow₀ (by linarith [h.logs])))
lemma mod_log {A : ℕ} (ha : 0 < A) (hu : (A:ℝ) ≤ x^4) :
    log (wheel p x A) ≤ 8 * step p x := by
  have hq := primorial_pos (cut p x)
  have he : (primorial (cut p x):ℝ) ≤ (4:ℝ)^(cut p x) :=
    by exact_mod_cast primorial_le_four_pow (cut p x)
  have hA := log_le_log (by positivity) hu
  rw [log_pow] at hA
  push_cast at hA
  have hlog := log_le_log (by positivity) he
  rw [log_pow] at hlog
  have h' := mul_le_mul h.cut_le (log_le_self (show (0:ℝ) ≤ 4 by norm_num))
    (log_nonneg (by norm_num)) h.positive.le
  rw [wheel,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith only [hA,hlog,h',h.upper]

lemma quotient {A : ℕ} (hA : (A:ℝ) ≤ x * log x ^ 2) :
    log (↑(6*A / cut p x):ℝ) ≤ (p+3:ℝ)*log (log x) := by
  have hl0 := h.logs_pos
  have hx0 := h.pos
  by_cases h0 : 6*A / cut p x = 0
  · rw [h0,Nat.cast_zero,log_zero]
    have := log_nonneg (show 1 ≤ log x by linarith [h.logs])
    positivity
  have hu : (↑(6*A / cut p x):ℝ) ≤ log x^(p+3) := by
    have hs := h.positive
    calc
      _ ≤ (↑(6*A:ℕ):ℝ)/(cut p x:ℝ) := Nat.cast_div_le
      _ ≤ (6*(x*log x^2))/(step p x/2) := by
        push_cast
        exact div_le_div₀ (by positivity) (by gcongr) (by positivity) h.lower
      _ = 12 * log x^(p+2) := by rw [step,pow_add]; field_simp; ring
      _ ≤ _ := by rw [pow_succ _ (p+2),mul_comm]; exact
        mul_le_mul_of_nonneg_left h.logs (by positivity)
  have hm := log_le_log (by positivity) hu
  simpa [log_pow] using hm

end Cutoff
end
end Goldbach.Sharp
