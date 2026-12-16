import Analytic.Weights.Harmonic

/-! # Bounds on the number of labels at a single prime

Ordinary primes see only the fixed set of boosting labels. A prime
above x^40 may also see up to x cancelling labels. For these primes
we need and obtain a much smaller total error.
-/
namespace Goldbach.Weights
open Filter Finset Real Asymptotics
noncomputable section

variable {x m : ℝ} {p k : ℕ} {P B : Finset ℕ}

lemma ready_of_power (hp : p.Prime) (h : (18*(m+2)^2)^5 ≤ (p:ℝ)) :
    9 * (m+2)^2 * v p ≤ (p:ℝ)^(-(4/5:ℝ)) := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : 18*(m+2)^2 ≤ (p:ℝ)^(1/5:ℝ) := by
    rw [one_div, le_rpow_inv_iff_of_pos (by positivity) h0.le (by norm_num)]
    simpa using (show (18*(m+2)^2)^(↑(5:ℕ):ℝ) ≤ (p:ℝ) by rw [Real.rpow_natCast]; exact h)
  rw [show -(4/5:ℝ) = 1/5-1 by norm_num, Real.rpow_sub_one h0.ne']
  apply le_trans _ (div_le_div_of_nonneg_right he h0.le)
  apply (mul_le_mul_of_nonneg_left (v_le hp) (by positivity : 0 ≤ 9*(m+2)^2)).trans
  exact le_of_eq (by ring)

lemma sparse_of_ready (hp : p.Prime) (h : 9 * (m+2)^2 * v p ≤ (p:ℝ)^(-(4/5:ℝ))) :
    m * (4*v p) ≤ 1 := by
  have h0 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  apply le_trans _ (h.trans (rpow_le_one_of_one_le_of_nonpos h0 (by norm_num)))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (v_pos hp).le
  nlinarith [sq_nonneg (m+1),sq_nonneg (2*m+4),sq_nonneg (m+2),
    sq_nonneg (3*m+5)]

lemma error_per_prime (hp : p.Prime) {D : ℝ} (hd : 0 < D)
    (hm : 0 ≤ m) (h : 40 * (m+2)^3 * D ≤ (p:ℝ)) :
    localError m p ≤ 1/D * v p := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [localError,sq,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (v_pos hp).le
  apply le_trans (mul_le_mul_of_nonneg_left (v_le hp) (by positivity : 0 ≤ 20*(m+2)^3))
  rw [←mul_div_assoc,div_le_div_iff₀ h0 hd]
  linarith only [h]

lemma large_prime_powers (hx : 5000 ≤ x) (hm : 0 ≤ m) (hu : m+2 ≤ 3*x)
    (hp : x^40 ≤ (p:ℝ)) :
    (18*(m+2)^2)^5 ≤ (p:ℝ) ∧ 40*(m+2)^3*(4*x^21) ≤ (p:ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  constructor
  · calc
      _ ≤ (18*(3*x)^2)^5 := by gcongr
      _ = (162*x^2)^5 := by ring
      _ ≤ (x*x^2)^5 := by gcongr; linarith
      _ = x^15 := by ring
      _ ≤ x^40 := pow_le_pow_right₀ hx1 (by decide)
      _ ≤ _ := hp
  calc
    _ ≤ 40*(3*x)^3*(4*x^21) := by gcongr
    _ = 4320*x^24 := by ring
    _ ≤ x*x^24 := by gcongr; linarith
    _ = x^25 := by ring
    _ ≤ x^40 := pow_le_pow_right₀ hx1 (by decide)
    _ ≤ _ := hp

lemma small_prime_powers (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (18*((k:ℝ)+2)^2)^5 ≤ √x ∧
      40*((k:ℝ)+2)^3*(400*log x) ≤ √x := by
  filter_upwards [tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop ((18*((k:ℝ)+2)^2)^5)),
    (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
      (show 0 < 1 / (16000*((k:ℝ)+2)^3) by positivity),
    eventually_ge_atTop (1:ℝ)] with x h₁ h₂ hx
  rw [←sqrt_eq_rpow,norm_eq_abs,abs_of_nonneg (log_nonneg hx),norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h₂
  exact ⟨h₁,by linarith only [h₂]⟩

/-- A sufficient set of scalar and primewise inequalities, valid eventually
for any fixed k. -/
theorem local_sizes (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ P B : Finset ℕ, Primes P → B ⊆ P →
      (∀ p ∈ P, log x / 2 ≤ log p) → (∀ p ∈ B, x^40 < (p:ℝ)) →
      (∑ p ∈ P, v p) ≤ 4*log x → LocalScale P B k x := by
  filter_upwards [small_prime_powers k,eventually_ge_atTop (5000:ℝ),
    eventually_ge_atTop (k:ℝ)] with x he hx hk P B hP hsub hlog hB hv
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hxl : log x ≤ x := log_le_self hx0.le
  have hn (p : ℕ) := slots_nonneg hx0.le B k p
  have hm (p : ℕ) : slots k x B p + 2 ≤ 3*x := by
    unfold slots; split <;> linarith
  have ha (p : ℕ) (hp : p ∈ P) :
      (18*(slots k x B p+2)^2)^5 ≤ (p:ℝ) ∧
      40 * (slots k x B p+2)^3 * (400 * log x) ≤ (p:ℝ) := by
    by_cases h : p ∈ B
    · obtain ⟨h₁,h₂⟩ := large_prime_powers hx (hn p) (hm p) (hB p h).le
      refine ⟨h₁,le_trans ?_ h₂⟩
      apply mul_le_mul_of_nonneg_left _ (by have := hn p; positivity)
      have ht : x^2 ≤ x^21 := pow_le_pow_right₀ hx1 (by decide)
      nlinarith
    have hs : √x ≤ (p:ℝ) := by
      have h0 : 0 < (p:ℝ) := by exact_mod_cast (hP p hp).pos
      rw [←log_le_log_iff (by positivity) h0,log_sqrt hx0.le]
      exact hlog _ hp
    simp [slots,h]
    exact ⟨he.1.trans hs,he.2.trans hs⟩
  have hr (p : ℕ) (hp : p ∈ P) := ready_of_power (hP _ hp) (ha _ hp).1
  refine ⟨hx1,hP,hsub,fun p hp => sparse_of_ready (hP _ hp) (hr p hp),hr,?_,?_⟩
  · calc
      _ ≤ ∑ p ∈ P, 1/(400*log x) * v p :=
        sum_le_sum fun p hp => error_per_prime (hP _ hp) (by positivity) (hn _) (ha _ hp).2
      _ ≤ 1/(400*log x)*(4*log x) := by rw [←mul_sum]; gcongr
      _ = _ := by field_simp; norm_num
  have hv' := (sum_le_sum_of_subset_of_nonneg (f:=v) hsub
    (fun p hp _ => (v_pos (hP _ hp)).le)).trans hv
  calc
    _ ≤ ∑ p ∈ B, 1/(4*x^21) * v p :=
      sum_le_sum fun p hp => error_per_prime (hP _ (hsub hp)) (by positivity) (hn _)
        (large_prime_powers hx (hn p) (hm p) (hB p hp).le).2
    _ ≤ 1/(4*x^21)*(4*x) := by rw [←mul_sum]; gcongr; linarith
    _ = _ := by field_simp

end
end Goldbach.Weights
