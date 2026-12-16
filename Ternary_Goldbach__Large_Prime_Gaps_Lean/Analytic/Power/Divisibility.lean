import Analytic.Sharp.Supply
import Goldbach.Power.Modulus

/-! # Divisibility by the entire preliminary modulus

Write x = log(n!+3). If log R ≤ (log x)² then each prime exponent
in R is at most 2(log x)². For primes up to x/(log x)⁴ this suffices
to put the full prime power in n!.
-/
namespace Goldbach.Power
open Real Filter Finset Triple Sharp
noncomputable section
variable {p n Y : ℕ} {x : ℝ}

lemma factorial_modulus (hp : 4 ≤ p) (hn : 2 ≤ n) (hx : x = log (factTarget n))
    (hl : 16 ≤ log x) (hc : Cutoff p x) (hy : 0 < Y)
    (hlog : log Y ≤ log x ^ 2) (hsm : SmoothAt (cut p x) Y) : Y ∣ n.factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r a hr hd
  by_cases ha : a = 0
  · simp [ha]
  have hl₀ := hc.logs_pos
  have hm := hsm r hr ((dvd_pow_self r ha).trans hd)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have he := log_le_log (show (0:ℝ) < ↑(r^a:ℕ) from Nat.cast_pos.mpr (pow_pos hr.pos _))
    (Nat.cast_le.mpr (Nat.le_of_dvd hy hd))
  rw [Nat.cast_pow,log_pow] at he
  have h₂ : 1/2 ≤ log (r:ℝ) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at hh
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hr.two_le : (2:ℝ) ≤ r)]
  have ha' : (a:ℝ) ≤ 2*log x^2 := by
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg a)]
  have hu := (Nat.cast_le.mpr hm).trans hc.cut_le
  have hv : (r:ℝ) * log x^p ≤ x := (le_div_iff₀ (by positivity)).mp hu
  have hs : 4*log x^3 ≤ log x^p := by
    calc
      _ ≤ log x*log x^3 := by gcongr; linarith
      _ = log x^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hp
  apply pow_dvd_factorial hr.pos
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*log x by positivity)
  calc
    _ ≤ (2*log x^2)*r*(2*log x) := by gcongr
    _ = r*(4*log x^3) := by ring
    _ ≤ r*log x^p := mul_le_mul_of_nonneg_left hs hr'.le
    _ ≤ x := hv
    _ ≤ n*(2*log x) := (fact_upper hn hx hl).trans_eq (by ring)

lemma permissible (hc : Cutoff p x) (hy : 0 < Y) (hsm : SmoothAt (cut p x) Y)
    (hlog : log Y ≤ Sharp.step p x) : Permissible p x Y := by
  have hx : 1 ≤ x := by linarith [hc.logs,log_le_self hc.pos.le]
  refine ⟨hy,fun r hr hd => ((Nat.cast_le.mpr (hsm r hr hd)).trans hc.small).trans
    (le_self_pow₀ hx (by decide)),?_⟩
  have hq := primorial_pos (cut p x)
  have he : (primorial (cut p x):ℝ) ≤ (4:ℝ)^(cut p x) :=
    by exact_mod_cast primorial_le_four_pow (cut p x)
  have h := log_le_log (by positivity) he
  rw [log_pow] at h
  have h' := mul_le_mul hc.cut_le (log_le_self (show (0:ℝ) ≤ 4 by norm_num))
    (log_nonneg (by norm_num)) hc.positive.le
  rw [Sharp.wheel,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith only [hlog,h,h',hc.positive]

lemma modulus_bounds {k b : ℕ} (C : Schedule k b) (hp : 4 ≤ p) :
    ∀ᶠ n : ℕ in atTop, let X : ℝ := factTarget n
      ∀ t : ℕ, C.T ≤ t → 0 < t → (C.diameter t:ℝ) ≤ H X → C.Smooth (cut p (log X)) t →
        log (C.modulus t) ≤ log (log X)^2 ∧ Permissible p (log X) (C.modulus t) ∧
          C.modulus t ∣ n.factorial := by
  let c : ℝ := (↑(b*C.K+1:ℕ):ℝ)*4
  have hc : 0 < c := by unfold c; positivity
  have ht := tendsto_log_atTop.comp fact_increases
  have hl := tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop (2:ℕ),fact_increases.eventually H_upper,
    ht.eventually (eventual_cutoff (show 2 ≤ p by omega)),ht.eventually (step_dominates p hc),
    hl.eventually (eventually_ge_atTop c),hl.eventually (eventually_ge_atTop 16),
    ht.eventually ((cut_top p).eventually (eventually_ge_atTop (C.L:ℝ)))]
    with n hn hh hcut hstep hc' hlarge hL
  dsimp only
  intro t ht' hpos hu hsm
  let x := log (factTarget n)
  have hl₀ : 0 < log x := hcut.logs_pos
  have hy := C.mod_pos ht' hpos
  have hs := C.mod_smooth ht' (Nat.cast_le.mp hL) hsm
  have hpow : (C.modulus t:ℝ) ≤ (x^4)^(b*C.K+1) :=
    (Nat.cast_le.mpr (C.mod_upper ht' hpos)).trans (by rw [Nat.cast_pow]; gcongr; exact hu.trans hh)
  have h := log_le_log (by positivity) hpow
  rw [log_pow,log_pow,←mul_assoc] at h
  have hy' : log (C.modulus t) ≤ c * log x := by simpa [c] using h
  have hlog := hy'.trans ((mul_le_mul_of_nonneg_right (show c ≤ log x from hc') hl₀.le).trans_eq
    (sq (log x)).symm)
  exact ⟨hlog,permissible hcut hy hs (hy'.trans hstep),
    factorial_modulus hp hn rfl hlarge hcut hy hlog hs⟩

end
end Goldbach.Power
