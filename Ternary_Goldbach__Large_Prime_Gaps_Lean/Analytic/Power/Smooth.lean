import Analytic.Sharp.Cover
import Analytic.Shared.Differences

/-! # Smooth differences for an arbitrary fixed logarithmic cutoff -/
namespace Goldbach.Power
open Real Filter Finset Weights Sharp
noncomputable section

lemma few_large_factors {K p : ℕ} (hK : 0 < K) (hp : 2 ≤ p) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℕ, (t:ℝ) ≤ H X →
      (∑ r ∈ primeSlice (cut p (log X)) t, 1/(r:ℝ)) ≤ 1/(8*K) := by
  have he : 0 < 1/(8*(K:ℝ))/(p+3:ℝ) := by positivity
  filter_upwards [tendsto_log_atTop.eventually (Shared.dyadic_count he),
    tendsto_log_atTop.eventually (Sharp.prime_bound p),
    tendsto_log_atTop.eventually (eventual_cutoff hp),large_logs]
    with X hd hπ c hl t hb
  let x := log X
  let u := cut p x
  have hx : 0 < x := c.pos
  have hL : 0 < log x := c.logs_pos
  have h₁ : 2 ≤ log x := by linarith [show 12 ≤ log x from c.logs]
  obtain ⟨j,hj,hj'⟩ := hd
  have hj₀ : x ≤ (2:ℝ)^j * screen x := by simpa [x] using hj
  have hj₁ : log x^2 ≤ (2:ℝ)^j := by
    have h := hj₀.trans (mul_le_mul_of_nonneg_left (screen_upper hx.le) (by positivity))
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at h
    exact le_of_mul_le_mul_right (by linarith only [h]) hx
  have hj₂ : log x ≤ (2:ℝ)^j := (show log x ≤ log x^2 by nlinarith).trans hj₁
  have hu : x ≤ 2*log x^p*(u:ℝ) := by
    have h : x/log x^p/2 ≤ u := c.lower
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)] at h
    linarith only [h]
  have hupper : t ≤ 2^(j*(p+3))*u := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply hb.trans
    apply (span_upper hx.le hl.2.2.1).trans
    push_cast
    calc
      _ ≤ 2*log x^p*(u:ℝ)*log x^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
      _ ≤ log x*log x^p*(u:ℝ)*log x^2 := by gcongr
      _ = log x^(p+3) * u := by rw [pow_add]; ring
      _ ≤ ((2:ℝ)^j)^(p+3) * u := by gcongr
      _ = _ := by rw [pow_mul]
  have h := Shared.shell_bound c.nonzero hL c.height hπ (j*(p+3)) (slice_primes u t)
    (fun _ h => (mem_primeSlice.mp h).2.1)
    (fun _ h => (mem_primeSlice.mp h).2.2.trans hupper)
  apply h.trans
  change (16*(j:ℝ)+1)/log x ≤ _ at hj'
  push_cast
  have h' := (le_div_iff₀ (by positivity : 0 < (p:ℝ)+3)).mp hj'
  rw [div_mul_eq_mul_div] at h'
  apply le_trans _ h'
  apply div_le_div_of_nonneg_right _ hL.le
  linarith [Nat.cast_nonneg (α:=ℝ) p]

end
end Goldbach.Power
