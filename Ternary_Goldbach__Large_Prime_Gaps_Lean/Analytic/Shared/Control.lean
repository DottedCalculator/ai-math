import Analytic.Shared.Differences
import Analytic.Weights.Supply
import Goldbach.Shared.Factors

/-! # Uniformity of the two row bounds on the chosen prime sets -/
namespace Goldbach.Shared
open Real Finset Filter Weights LongGapsBetweenPrimes
noncomputable section

variable {P B : SetP} {x X ε R : ℝ} {k : ℕ}

lemma medium_primes (h : Band P x R) :
    (∑ p ∈ P with ¬ x^40 < (↑(p:ℕ):ℝ), 1/(↑(p:ℕ):ℝ)) ≤ 90 := by
  have hx : 1 ≤ x := by linarith [h.huge]
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := by linarith [h.logs]
  let m := ⌊x^40⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by push_cast; exact one_le_pow₀ hx)
  have hlogm : log m ≤ 40*log x := by
    have h0 : 0 < (m:ℝ) := by exact_mod_cast hm
    simpa [log_pow] using log_le_log h0 (Nat.floor_le (by positivity : 0 ≤ x^40))
  apply le_of_mul_le_mul_left _ (show 0 < log x / 2 by positivity)
  rw [mul_sum]
  let S := P.filter (fun p : ℕ => ¬x^40 < (p:ℝ))
  have hs : S ⊆ m.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_of_not_gt (mem_filter.mp hp).2),
      h.primes _ (mem_filter.mp hp).1⟩
  calc
    _ ≤ ∑ p ∈ S, log p / p := by
      apply sum_le_sum
      intro p hp
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (h.large_log (mem_filter.mp hp).1) (by positivity)
    _ ≤ ∑ p ∈ m.primesLE, log p / p := sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => div_nonneg (log_natCast_nonneg _) (by positivity))
    _ ≤ log m + log 4 := sum_prime_log_div_le hm
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),h.logs]

lemma reciprocal_v {p : ℕ} (hp : p.Prime) : 1/(p:ℝ) ≤ v p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact one_div_le_one_div_of_le (by linarith : 0 < (p:ℝ)-1) (by linarith)

theorem row_control (h : Band P x R) (hx : 4 ≤ x) (hv : ∑ p ∈ P, v p ≤ 4*log x)
    (k : ℕ) :
    RowBound P (rightFactor (highPrimes x P) k) (decay (highPrimes x P) k) 100 := by
  let B := highPrimes x P
  have hx0 : 0 < x := by linarith
  refine ⟨h.primes,fun _ hp => right_pos (h.primes _ hp) _ _,
    fun _ hp => decay_pos (h.primes _ hp) _ _,?_,?_⟩
  · intro p hp
    by_cases hm : p ∈ B
    · exact (high_factors (h.primes _ hp) hm k hx (high_min hm).le).1
    exact (low_factors (h.primes _ hp) hm k x).1
  let f := fun p => rightFactor B k p * decay B k p
  have hsmall : (∑ p ∈ P with ¬x^40 < (↑(p:ℕ):ℝ), f p) ≤ 90 := by
    apply le_trans _ (medium_primes h)
    apply sum_le_sum
    intro p hp
    have hm : p ∉ B := fun hm => (mem_filter.mp hp).2 (high_min hm)
    exact (low_factors (h.primes _ (mem_filter.mp hp).1) hm k x).2.1
  have hlarge : (∑ p ∈ B, f p) ≤ 10 := by
    calc
      _ ≤ ∑ p ∈ B, 1/x^2 * v p := by
        apply sum_le_sum
        intro p hp
        have hpr := h.primes p (high_sub hp)
        exact (high_factors hpr hp k hx (high_min hp).le).2.1.trans
          (mul_le_mul_of_nonneg_left (reciprocal_v hpr) (by positivity))
      _ ≤ 1/x^2 * (4*log x) := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg high_sub
          (fun _ hp _ => (v_pos (h.primes _ hp)).le)).trans hv
      _ ≤ _ := by
        rw [one_div,inv_mul_le_iff₀ (by positivity)]
        nlinarith [log_le_self hx0.le]
  change ∑ p ∈ P, f p ≤ 100
  rw [←sum_filter_add_sum_filter_not P (fun p : ℕ => x^40 < (p:ℝ))]
  exact (add_le_add hlarge hsmall).trans (by norm_num)

lemma diff_penalty (h : Band P x R) (hx : 4 ≤ x)
    (hu : fixedCost k ≤ screen x) {p : ℕ} (hp : p ∈ P) :
    penalty (leftFactor (highPrimes x P) k x) p ≤ 1 ∧
      penalty (leftFactor (highPrimes x P) k x) p ≤ fixedCost k * (1/p) + 1/x^2 := by
  have hc := fixedCost_pos k
  by_cases hm : p ∈ highPrimes x P
  · have hb := (high_factors (h.primes _ hp) hm k hx (high_min hm).le).2.2
    exact ⟨hb.trans (one_div_le_one_div_of_le zero_lt_one
      (show 1 ≤ x^2 by nlinarith) |>.trans_eq (by norm_num)),
      hb.trans (le_add_of_nonneg_left (by positivity))⟩
  rw [(low_factors (h.primes _ hp) hm k x).2.2]
  refine ⟨?_,le_add_of_nonneg_right (by positivity)⟩
  have ht := hu.trans (Nat.cast_le.mpr (h.above p hp).le)
  rw [mul_one_div,div_le_one (hc.trans_le ht)]
  exact ht

theorem diff_control (k : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ P : SetP, Band P (log X) (quota*log X) →
      DiffBound P (leftFactor (highPrimes (log X) P) k (log X)) X ε := by
  let δ := log (1+ε)
  have hδ : 0 < δ := log_pos (by linarith)
  have hc := fixedCost_pos k
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2/δ)),
    tendsto_log_atTop.eventually (tendsto_screen.eventually (eventually_ge_atTop (fixedCost k))),
    tendsto_log_atTop.eventually (reciprocal_small (show 0 < δ/(2*fixedCost k) by positivity))]
    with X hx hδx hu hrec P h
  let x := log X
  let β := leftFactor (highPrimes x P) k x
  have hx0 : 0 < x := by unfold x; linarith
  refine ⟨h.primes,he.le,fun _ hp => (diff_penalty h hx hu hp).1,?_⟩
  intro m hm hmx
  let S := P.filter (· ∣ m)
  have hs : S ⊆ P := filter_subset _ _
  have hl : ∑ p ∈ S, log p ≤ x :=
    log_sum_divisor (h.primes.sub hs) (fun _ hh => (mem_filter.mp hh).2) hm hmx
  have hcard : (S.card:ℝ) ≤ x := by
    apply le_trans _ hl
    simpa using (sum_le_sum (s:=S) (f:=fun _ => (1:ℝ)) (g:=fun p : ℕ => log p)
      (fun p hp => by linarith [h.large_log (hs hp),h.logs]))
  have hsum := hrec (Nat.cast_pos.mp (hc.trans_le hu)) h.cut S
    (h.primes.sub hs) (fun _ hh => h.above _ (hs hh)) hl
  have hp : ∑ p ∈ S, penalty β p ≤ δ := by
    apply (sum_le_sum (fun p hp => (diff_penalty h hx hu (hs hp)).2)).trans
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left hsum hc.le)
      (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/x^2))).trans
    change fixedCost k * (δ/(2*fixedCost k)) + x*(1/x^2) ≤ δ
    rw [show fixedCost k * (δ/(2*fixedCost k)) = δ/2 by field_simp,
      show x*(1/x^2) = 1/x by field_simp]
    have hx' : 2/δ ≤ x := hδx
    have hh : 1/x ≤ δ/2 := by
      rw [div_le_div_iff₀ hx0 (by norm_num)]
      linarith [(div_le_iff₀ hδ).mp hx']
    linarith
  have he' := (prod_bound (P:=S) (b:=penalty β) (fun p _ => by unfold penalty; positivity)).trans
    (exp_le_exp.mpr hp)
  rw [show exp δ = 1+ε from exp_log (by positivity)] at he'
  change (∏ p ∈ S, (1+penalty β p))-1 ≤ ε
  linarith

end
end Goldbach.Shared
