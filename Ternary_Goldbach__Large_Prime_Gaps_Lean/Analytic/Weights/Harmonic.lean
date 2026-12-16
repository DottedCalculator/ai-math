import Goldbach.Weights.Euler
import Goldbach.Parameters
import LongGapsBetweenPrimes

/-! # Uniform constant-factor estimates for the harmonic divisor sums

All primes in the ambient set are above the wheel cutoff. For a lower
bound we only need the primes above x^40. Both cutoffs have logarithm
comparable with log x. The Mertens bounds below come from the formal
large-gap proof.
-/
namespace Goldbach.Weights
open Real Finset LongGapsBetweenPrimes
noncomputable section

def lowerC := 1/(4000 * exp 6)
def upperC := 16 * exp 6

lemma lowerC_pos : 0 < lowerC := by unfold lowerC; positivity
lemma upperC_pos : 0 < upperC := by unfold upperC; positivity

lemma lowerC_le : lowerC ≤ upperC := by
  unfold lowerC upperC
  rw [div_le_iff₀ (by positivity)]
  nlinarith [show 1 ≤ exp 6 by exact one_le_exp (by norm_num)]

lemma euler_all (m : ℕ) : euler m.primesLE = eulerProduct m 1 := by
  apply prod_congr rfl
  intro p hp
  rw [v_identity (primes_le _ _ hp),Real.rpow_neg_one]

lemma euler_lower (m : ℕ) : log m ≤ euler m.primesLE := by
  rw [euler_all]
  exact log_le_eulerProduct_one _

lemma euler_upper {m : ℕ} (hm : 2 ≤ m) :
    euler m.primesLE ≤ exp 6 * (1+log m) := by
  rw [euler_all]
  exact eulerProduct_one_le hm

variable {P S : Finset ℕ} {m : ℕ} {x t b R : ℝ}

lemma v_sum_bound (hs : S ⊆ m.primesLE) (hl : 12 ≤ log x) (hx : 1 ≤ x)
    (hm : 2 ≤ m) (hlog : log m ≤ x) : ∑ p ∈ S, v p ≤ 4 * log x := by
  have hp := primes_le m
  have he : euler S ≤ exp 6 * (2*x) :=
    (euler_mono hp hs).trans ((euler_upper hm).trans
      (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le))
  have hx0 : 0 < x := by linarith
  refine (sum_v_log_euler (hp.sub hs)).trans ?_
  have h := log_le_log (euler_pos (hp.sub hs)) he
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul (by norm_num) hx0.ne'] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma v_log_bound (hs : S ⊆ m.primesLE) (hm : 1 ≤ m) :
    ∑ p ∈ S, log p * v p ≤ 2 * (log m + log 4) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_prime_log_div_le hm) (by norm_num))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    mul_nonneg (by norm_num) (div_nonneg (log_natCast_nonneg p) (by positivity))))
  apply sum_le_sum
  intro p hp
  calc
    _ ≤ log p * (2 / (p:ℝ)) :=
      mul_le_mul_of_nonneg_left (v_le (primes_le _ _ (hs hp))) (log_natCast_nonneg _)
    _ = _ := by ring

lemma log_exp_floor (ht : 4 ≤ t) :
    2 ≤ ⌊exp t⌋₊ ∧ t/2 ≤ log ⌊exp t⌋₊ ∧ log ⌊exp t⌋₊ ≤ t := by
  have hm : 2 ≤ ⌊exp t⌋₊ := Nat.le_floor (by push_cast; linarith [add_one_le_exp t])
  have hm' : (2:ℝ) ≤ ⌊exp t⌋₊ := by exact_mod_cast hm
  have hm0 : 0 < (⌊exp t⌋₊:ℝ) := by linarith
  refine ⟨hm,?_,(log_le_iff_le_exp hm0).mpr (Nat.floor_le (exp_pos _).le)⟩
  have h := log_le_log (exp_pos t) (show exp t ≤ 2*(⌊exp t⌋₊:ℝ) by
    linarith [Nat.lt_floor_add_one (exp t)])
  rw [log_exp,log_mul (by norm_num) hm0.ne'] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma layer_size (hl : 12 ≤ log x) (ht : log x ^ 6 ≤ t) :
    1280 * log x ≤ t ∧ 4 * log x ^ 3 ≤ t ∧ 100 ≤ t := by
  have h5 : (12:ℝ)^5 ≤ log x ^ 5 := by gcongr
  have h3 : (12:ℝ)^3 ≤ log x ^ 3 := by gcongr
  have h₁ : 1280 * log x ≤ t := by nlinarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ log x by linarith)]
  exact ⟨h₁,by nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ log x ^ 3 by positivity)],by linarith⟩

/-- The same estimates work for both the boosting and cancelling sets. -/
structure Band (P : Finset ℕ) (x R : ℝ) (cutoff : ℕ := screen x) : Prop where
  screen_le : (cutoff:ℝ) ≤ x
  huge : 2 ≤ x
  logs : 12 ≤ log x
  cut : log x / 2 ≤ log cutoff
  limit : R ≤ x
  primes : Primes P
  above : ∀ p ∈ P, cutoff < p
  cover : ∀ p : ℕ, p.Prime → x^40 < (p:ℝ) → (p:ℝ) ≤ exp R → p ∈ P

namespace Band
variable {cutoff : ℕ} (h : Band P x R cutoff)
include h

lemma large_log {p : ℕ} (hp : p ∈ P) : log x/2 ≤ log p := by
  have he : 0 < (cutoff:ℝ) := by
    by_contra! h0
    have hl := h.cut
    rw [le_antisymm h0 (Nat.cast_nonneg _),log_zero] at hl
    linarith [h.logs]
  exact h.cut.trans (log_le_log he (Nat.cast_le.mpr (h.above _ hp).le))

lemma below (ht : log x ^ 6 ≤ t) (hr : t ≤ R) :
    lowerC * t / log x ≤ harmonicMass P t := by
  obtain ⟨hl,_,ht0⟩ := layer_size h.logs ht
  obtain ⟨hm,hml,hmu⟩ := log_exp_floor (show 4 ≤ t/16 by linarith)
  let m := ⌊exp (t/16)⌋₊
  let W := ⌊x^40⌋₊
  have hx : 1 ≤ x := by linarith [h.huge]
  have hxp : 0 < x := by linarith
  have hlp : 0 < log x := by linarith [h.logs]
  have hw : 2 ≤ W := Nat.le_floor (by
    push_cast
    exact h.huge.trans (le_self_pow₀ hx (by decide)))
  have hwp : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hwlog : log W ≤ 40 * log x := by
    have h' := log_le_log hwp (Nat.floor_le (by positivity : 0 ≤ x^40))
    simpa [log_pow] using h'
  have hwm : W ≤ m := by
    have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from lt_of_lt_of_le (by decide) hm)
    exact Nat.cast_le.mp ((log_le_log_iff hwp hmp).mp (hwlog.trans (by
      unfold m
      linarith)))
  have hsub : primeSlice W m ⊆ P := by
    intro p hp
    obtain ⟨hp,hw',hm'⟩ := mem_primeSlice.mp hp
    apply h.cover _ hp (Nat.floor_lt (by positivity) |>.mp hw')
    exact ((Nat.cast_le.mpr hm').trans (Nat.floor_le (exp_pos _).le)).trans
      (exp_le_exp.mpr (by linarith))
  have hsum : (∑ p ∈ primeSlice W m, log p * v p) ≤ t/2 :=
    (v_log_bound (show primeSlice W m ⊆ m.primesLE from sdiff_subset) (by unfold m; omega)).trans
      (by unfold m; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
  apply le_trans _ (lower_mass h.primes hsub (by linarith) hsum)
  have hew : euler W.primesLE ≤ exp 6 * (41 * log x) :=
    (euler_upper hw).trans (mul_le_mul_of_nonneg_left (by linarith [h.logs]) (exp_pos _).le)
  have he : t/16/2 ≤ euler (primeSlice W m) * (exp 6 * (41 * log x)) := by
    apply hml.trans
    have he := euler_lower m
    rw [←euler_split hwm] at he
    exact he.trans (mul_le_mul_of_nonneg_left hew (euler_pos (slice_primes _ _)).le)
  rw [lowerC]
  have he6 := exp_pos 6
  field_simp
  nlinarith only [he,show 0 ≤ t by linarith]

lemma above_bounds (ht : log x ^ 6 ≤ t) (hr : t ≤ R) :
    euler (primeSlice cutoff ⌊exp t⌋₊) ≤ 4 * exp 6 * t / log x ∧
    ∑ p ∈ primeSlice cutoff ⌊exp t⌋₊, v p ≤ 4 * log x := by
  obtain ⟨hl,_,ht0⟩ := layer_size h.logs ht
  obtain ⟨hm,hml,hmu⟩ := log_exp_floor (show 4 ≤ t by linarith)
  have hx : 1 ≤ x := by linarith [h.huge]
  refine ⟨?_,v_sum_bound (show primeSlice cutoff ⌊exp t⌋₊ ⊆ (⌊exp t⌋₊).primesLE from
    sdiff_subset) h.logs hx hm (hmu.trans (hr.trans h.limit))⟩
  have hs : cutoff ≤ ⌊exp t⌋₊ := by
    apply Nat.le_floor
    exact h.screen_le.trans ((log_le_iff_le_exp (by linarith : 0 < x)).mp
      (by linarith [h.logs]))
  have hlo := h.cut.trans (euler_lower _)
  have he := mul_le_mul_of_nonneg_left hlo
    (euler_pos (slice_primes cutoff ⌊exp t⌋₊)).le
  rw [euler_split hs] at he
  rw [le_div_iff₀ (by linarith [h.logs])]
  have hu := (euler_upper hm).trans
    (mul_le_mul_of_nonneg_left (by linarith : 1+log ⌊exp t⌋₊ ≤ 2*t) (exp_pos 6).le)
  linarith only [he, hu]

lemma flexible_layers {J : ℕ} {T : ℝ} (hb : 0 ≤ b) (hbl : b*(4*log x) ≤ T)
    (hj : 0 < J) (ht : log x ^ 6 ≤ T) (hr : 2^J*T ≤ R) :
    LayerBounds P b (log x) lowerC upperC T J := by
  have hl : 0 < log x := by linarith [h.logs]
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have htj (j : ℕ) (hj : j < J) : log x ^ 6 ≤ 2^j*T ∧ 2^j*T ≤ R :=
    ⟨ht.trans (le_mul_of_one_le_left ht0.le (one_le_pow₀ (by norm_num))),
      le_trans (by gcongr; norm_num) hr⟩
  refine ⟨h.primes,hb,hl,lowerC_pos,upperC_pos,ht0,hj,fun j hj =>
    h.below (htj j hj).1 (htj j hj).2,?_,?_⟩
  · intro j hj
    obtain ⟨h₁,h₂⟩ := htj j hj
    apply (upper_mass h.primes h.above _).trans
    apply (h.above_bounds h₁ h₂).1.trans
    unfold upperC
    gcongr
    norm_num
  intro j hj
  obtain ⟨h₁,h₂⟩ := htj j hj
  obtain ⟨he,hs⟩ := h.above_bounds h₁ h₂
  let u := 2^j*T
  have hu : 0 < u := by unfold u; positivity
  have hf : u + b * (∑ p ∈ primeSlice cutoff ⌊exp u⌋₊, v p) ≤ 2*u := by
    have h3 : T ≤ u := le_mul_of_one_le_left ht0.le (one_le_pow₀ (by norm_num))
    have h4 := (mul_le_mul_of_nonneg_left hs hb).trans hbl
    unfold u at *
    linarith only [h3,h4]
  apply (upper_price h.primes h.above u hu.le hb).trans
  apply (mul_le_mul hf he (euler_pos (slice_primes _ _)).le (by positivity)).trans
  change 2*u * (4 * exp 6 * u / log x) ≤ upperC * u^2 / log x
  rw [←mul_div_assoc,upperC]
  apply div_le_div_of_nonneg_right _ hl.le
  nlinarith only [show 0 ≤ exp 6 * u^2 by positivity]

lemma layers {J : ℕ} {T : ℝ} (hb : 0 ≤ b) (hbl : b ≤ log x ^ 2)
    (hj : 0 < J) (ht : log x ^ 6 ≤ T) (hr : 2^J*T ≤ R) :
    LayerBounds P b (log x) lowerC upperC T J := by
  have hl : 0 < log x := by linarith [h.logs]
  apply h.flexible_layers hb _ hj ht hr
  linarith only [mul_le_mul_of_nonneg_right hbl (show 0 ≤ 4*log x by positivity),
    (layer_size h.logs ht).2.1]

end Band
end
end Goldbach.Weights
