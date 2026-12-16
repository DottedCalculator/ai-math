import Goldbach.Sharp.Tail
import Analytic.Weights.Tuning

/-! # Divisor weights with a larger surcharge for unwanted shifts -/
namespace Goldbach.Sharp
open Real Filter Finset Weights
noncomputable section

theorem boost_at (m p : ℕ) :
    ∃ k : ℕ, m+2 ≤ k ∧
      ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ, Band P x (quota*x) (cut p x) →
        ∀ u : ℝ, log x/2 ≤ u → ∃ a : Family, Positive P k a (quota*x) ∧
          1000*((m:ℝ)+1)*x ≤ (k:ℝ) * (u * (gain P a ^ 2 / mass P a)) := by
  obtain ⟨k,J,γ,hk,hj,hg,hg₁,hg₂,hg₃⟩ := fixed_parameters m
  refine ⟨k,hk,?_⟩
  filter_upwards [(isLittleO_pow_log_id_atTop (n:=6)).bound hg,
    eventually_gt_atTop (0:ℝ)] with x ht hx P hp u hu
  rw [norm_eq_abs, abs_of_nonneg (by positivity),id_eq,norm_eq_abs,abs_of_pos hx] at ht
  have hq := quota_pos
  have hr : 0 < quota*x := by positivity
  have hw : 2^J * (γ*x) ≤ quota*x/2 := by
    linarith only [mul_le_mul_of_nonneg_right hg₁ hx.le]
  have H := hp.layers le_rfl (sq_nonneg _) hj ht (hw.trans (by linarith))
  refine ⟨boost (γ*x) J, H.good hr hw ?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hg₂ hx.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (H.gain_ratio hu) (Nat.cast_nonneg k))
  have h := mul_le_mul_of_nonneg_right hg₃ hx.le
  convert h using 1
  ring

lemma powers_small (p : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (80*log x) * ((1+log x^(p+2))*((2:ℝ)^steps x * log x^(p+6))) ≤ quota*x := by
  have hq := quota_pos
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    (isLittleO_log_rpow_rpow_atTop (↑(2*p+9:ℕ):ℝ) (show (0:ℝ)<1/2 by norm_num)).bound
      (show 0 < quota/160 by positivity)] with x hx hl hs
  have hlp : 0 < log x := by linarith
  rw [Real.rpow_natCast,←sqrt_eq_rpow,norm_eq_abs,abs_of_pos (by positivity),
    norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at hs
  calc
    _ ≤ (80 * log x) * ((2 * log x^(p+2)) * (√x * log x^(p+6))) := by
      have he := (steps_properties hx hl).2.2.2
      have h₂ : 1 ≤ log x^(p+2) := one_le_pow₀ (by linarith)
      gcongr
      linarith
    _ = 160 * √x * log x^(2*p+9) := by
      rw [show 2*p+9 = 1+(p+2)+(p+6) by omega,pow_add _ (1+(p+2)) (p+6),pow_add _ 1 (p+2),pow_one]
      ring
    _ ≤ 160 * √x * (quota/160 * √x) := by gcongr
    _ = quota*x := by linarith only [congrArg (quota * ·) (sq_sqrt hx.le)]

lemma price_bound {x b : ℝ} {u : ℕ} {P : Finset ℕ} (hp : Band P x (quota*x) u)
    {s : Finset ℕ} (hs : s ⊆ P) {y : ℝ} (hy : cost s ≤ y) (hb : 0 ≤ b) :
    price b s ≤ (1+b)*y := by
  have hh : (s.card:ℝ) ≤ cost s := by
    have he : ∀ p ∈ s, (1:ℝ) ≤ log p := by
      intro p hm
      linarith [hp.logs,hp.large_log (hs hm)]
    simpa [cost] using (sum_le_sum he)
  rw [price,add_mul,one_mul]
  exact add_le_add hy (mul_le_mul_of_nonneg_left (hh.trans hy) hb)

theorem cancel_at (p : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ, Band P x (quota*x) (cut p x) →
      ∃ d : Family, Cancels P ⌊shiftFraction*x⌋₊ d (log x ^ (p+2)) (rate x) (quota*x) := by
  have hc := lowerC_pos
  have hq := quota_pos
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    tendsto_log_atTop.eventually (eventually_ge_atTop (64/lowerC)),powers_small p]
    with x hx hl hl' hs P hp
  obtain ⟨hj,hj₁,hj₂,_⟩ := steps_properties hx hl
  have hl0 : 0 < log x := by linarith
  have hr : 0 < quota*x := mul_pos hq hx
  let T := log x^(p+6)
  let b := log x^(p+2)
  have hT : 0 < T := by unfold T; positivity
  have hb : 0 < b := by unfold b; positivity
  have ht : 64 ≤ lowerC * T := by
    rw [mul_comm,← div_le_iff₀ hc]
    exact hl'.trans (le_self_pow₀ (by linarith) (by omega : p+6 ≠ 0))
  have hT' : log x^6 ≤ T := pow_le_pow_right₀ (by linarith) (by omega : 6 ≤ p+6)
  let y := (2:ℝ)^steps x * T
  have hy : 0 < y := by unfold y; positivity
  have hu : (1+b)*y ≤ quota*x/2 := by
    have he : 2 ≤ 80*log x := by linarith
    have h' := mul_le_mul_of_nonneg_right he (show 0 ≤ (1+b)*y by positivity)
    have hm := h'.trans hs
    linarith only [hm]
  have ha : y ≤ quota*x := (le_mul_of_one_le_left hy.le
    (show 1 ≤ 1+b by linarith)).trans (hu.trans (by linarith))
  have hp' : b*(4*log x) ≤ T := by
    have hh : 4*log x ≤ log x^4 := by
      nlinarith [pow_le_pow_right₀ (show 1 ≤ log x by linarith) (show 2 ≤ 4 by decide)]
    unfold T
    rw [show p+6=p+2+4 by omega,pow_add _ (p+2)]
    exact mul_le_mul_of_nonneg_left hh hb.le
  have H := hp.flexible_layers hb.le hp' hj hT' ha
  have hb0 : 0 < rate x := by unfold rate; positivity
  refine ⟨_,H.bad hj₁ hj₂ ht hr hb0 ?_ (cancelling_cost hx)⟩
  intro s hsub hcost
  have hw := price_bound hp hsub hcost hb.le
  refine ⟨hw.trans hu,(mul_le_mul_of_nonneg_left hw hb0.le).trans ?_⟩
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ hr,one_mul]
  exact hs

end
end Goldbach.Sharp
