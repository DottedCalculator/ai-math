import Goldbach.Parameters
import Goldbach.Scales
import Mathlib.Data.Nat.Choose.Basic

/-! # Smooth divisors of n!

Write x = log(n!+3). If p^a ≤ x^4 and p ≤ x/log² x, then ap ≤ n
for large n. For small p use a ≤ 8 log x. Above √x use a ≤ 8.
-/
namespace Goldbach.Triple
open Real Filter
noncomputable section

def factTarget (n : ℕ) := n.factorial + 3
def SmoothAt (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ≤ u

lemma fact_increases : Tendsto (fun n : ℕ => (factTarget n:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  exact Nat.cast_le.mpr ((Nat.self_le_factorial n).trans (Nat.le_add_right ..))

lemma fact_odd {n : ℕ} (hn : 2 ≤ n) : Odd (factTarget n) := by
  obtain ⟨a,ha⟩ := Nat.dvd_factorial (by decide : 0 < 2) hn
  exact ⟨a+1,by unfold factTarget; omega⟩

lemma pow_dvd_factorial {p n a : ℕ} (hp : 0 < p) (ha : a*p ≤ n) :
    p^a ∣ n.factorial := by
  suffices h : p^a ∣ (a*p).factorial from h.trans (Nat.factorial_dvd_factorial ha)
  clear ha
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hp le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma fact_upper {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x = log (factTarget n))
    (hl : 16 ≤ log x) : x ≤ 2*n*log x := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  by_cases he : (n:ℝ) ≤ x
  · have ht : (factTarget n:ℝ) ≤ 4*(n:ℝ)^n := by
      have hf := Nat.factorial_pos n
      have hu := Nat.factorial_le_pow n
      exact_mod_cast (show factTarget n ≤ 4*n^n by unfold factTarget; omega)
    have hh := log_le_log (by unfold factTarget; positivity) ht
    have hn0 : 0 < (n:ℝ) := by linarith
    rw [←hx,log_mul (by norm_num) (by positivity),log_pow] at hh
    nlinarith [log_le_log hn0 he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  nlinarith

lemma multiplicity_bound {x : ℝ} {n a p : ℕ} (hl : 16 ≤ log x) (hx : 0 < x)
    (hu : x ≤ 2*n*log x) (hs : 16*log x^2 ≤ √x)
    (hp : p.Prime) (hsmall : p ≤ screen x) (hpow : (p:ℝ)^a ≤ x^4) :
    a*p ≤ n := by
  have hl0 : 0 < log x := by linarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow,log_pow] at hlog
  push_cast at hlog
  have hscreen := (Nat.cast_le.mpr hsmall).trans (screen_upper hx.le)
  have hu' := (le_div_iff₀ (sq_pos_of_pos hl0)).mp hscreen
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*log x)
  apply le_trans _ (hu.trans_eq (by ring : 2*(n:ℝ)*log x = n*(2*log x)))
  rcases le_total (√x) (p:ℝ) with h|h
  · have h₀ := log_le_log (sqrt_pos.mpr hx) h
    rw [log_sqrt hx.le] at h₀
    have h₁ : (a:ℝ) ≤ 8 := by
      apply le_of_mul_le_mul_right _ hl0
      linarith [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg a)]
    calc
      _ ≤ 8*p*(2*log x) := by gcongr
      _ = p*(16*log x) := by ring
      _ ≤ p*log x^2 := mul_le_mul_of_nonneg_left (by nlinarith) hp0.le
      _ ≤ _ := hu'
  have h₂ : 1/2 ≤ log (p:ℝ) := by
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at he
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)]
  have ha : (a:ℝ) ≤ 8*log x := by
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg a)]
  calc
    _ ≤ (8*log x)*√x*(2*log x) := by gcongr
    _ = 16*log x^2 * √x := by ring
    _ ≤ √x * √x := mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hx.le

lemma factorial_divisors :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ H (factTarget n) →
      SmoothAt (screen (log (factTarget n))) m → m ∣ n.factorial := by
  have ht := tendsto_log_atTop.comp fact_increases
  filter_upwards [eventually_ge_atTop (2:ℕ),fact_increases.eventually H_upper,
    ht.eventually (eventually_gt_atTop 0),ht.eventually
      (tendsto_log_atTop.eventually (eventually_ge_atTop 16)),
    ht.eventually ((isLittleO_log_rpow_rpow_atTop (2:ℕ)
      (show (0:ℝ)<1/2 by norm_num)).bound (show (0:ℝ)<1/16 by norm_num))]
      with n hn hh hx hl hs m hm hsize hsm
  let x := log (factTarget n)
  change ‖log x ^ (↑(2:ℕ):ℝ)‖ ≤ 1/16 * ‖x ^ (1/2:ℝ)‖ at hs
  rw [rpow_natCast,←sqrt_eq_rpow,norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at hs
  have hsq : 16 * log x^2 ≤ √x := by linarith
  have hu := fact_upper hn rfl hl
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp h
  by_cases ha : a = 0
  · simp [ha]
  have hsmall := hsm p hp ((dvd_pow_self p ha).trans h)
  have hpow : (p:ℝ)^a ≤ x^4 := by
    rw [←Nat.cast_pow]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hm h)).trans (hsize.trans hh)
  exact pow_dvd_factorial hp.pos (multiplicity_bound hl hx hu hsq hp hsmall hpow)

end
end Goldbach.Triple
