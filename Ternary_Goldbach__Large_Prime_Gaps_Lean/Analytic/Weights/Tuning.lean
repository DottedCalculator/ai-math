import Analytic.Weights.Harmonic

/-! # Choose both profiles on the same logarithmic budget

The number of dyadic steps for the boosting profile is fixed before
letting x tend to infinity. The cancelling profile uses floor(log x / 8)
steps. Its moment bound is enough to treat a fixed positive multiple of
x unwanted shifts.
-/
namespace Goldbach.Weights
open Real Finset Filter Asymptotics
noncomputable section

def quota : ℝ := 1/1048576
lemma quota_pos : 0 < quota := by unfold quota; norm_num
lemma quota_le : quota ≤ 1 := by unfold quota; norm_num

/-- The fixed number of positive coordinates may be very large. -/
theorem fixed_parameters (m : ℕ) :
    ∃ (k J : ℕ) (γ : ℝ), m+2 ≤ k ∧ 0 < J ∧ 0 < γ ∧
      2^J * γ ≤ quota/2 ∧
      32 * (k:ℝ) * J * upperC * γ ≤ quota * lowerC ∧
      1000 * ((m:ℝ)+1) ≤ (k:ℝ) * ((J:ℝ)^2 * lowerC^2 * γ / (16 * upperC)) := by
  have hc := lowerC_pos
  have hC := upperC_pos
  have hq := quota_pos
  obtain ⟨J,hJ⟩ := exists_nat_gt (1000 * ((m:ℝ)+1) * 1024 * upperC^2 / (quota*lowerC^3))
  have hj : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  have hj' : 0 < J := by exact_mod_cast hj
  have hj1 : 1 ≤ (J:ℝ) := by exact_mod_cast hj'
  let k : ℕ := 2^J+(m+2)
  have hk' : m+2 ≤ k := Nat.le_add_left _ _
  have hk : (2:ℝ)^J ≤ k := by exact_mod_cast (show 2^J ≤ k by unfold k; omega)
  have hk0 : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  let γ := quota * lowerC / (64 * k * J * upperC)
  have hg : 0 < γ := by unfold γ; positivity
  refine ⟨k,J,γ,hk',hj',hg,?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right hk hg.le).trans
    unfold γ
    field_simp
    nlinarith [lowerC_le, mul_le_mul_of_nonneg_right hj1 hC.le]
  · unfold γ
    field_simp
    norm_num
  calc
    _ ≤ J * quota * lowerC^3 / (1024 * upperC^2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [(div_lt_iff₀ (by positivity)).mp hJ]
    _ = _ := by unfold γ; field_simp; ring

theorem boosting (m : ℕ) :
    ∃ k : ℕ, m+2 ≤ k ∧
      ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ, Band P x (quota*x) →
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

def rate (x : ℝ) := 80*log x/(quota*x)

lemma exponential_tail {x : ℝ} (hx : 0 < x) :
    exp (-(rate x * (quota*x)/4)) ≤ 1/x^20 := by
  have hq := quota_pos
  rw [rate,div_mul_cancel₀ _ (by positivity),show 80 * log x / 4 = (↑(20:ℕ):ℝ) * log x by
    push_cast; ring,exp_neg,exp_nat_mul,exp_log hx,one_div]

def steps (x : ℝ) := ⌊log x/8⌋₊

lemma steps_properties {x : ℝ} (hx : 0 < x) (hl : 16 ≤ log x) :
    0 < steps x ∧ log x/16 ≤ steps x ∧ (steps x:ℝ) ≤ log x ∧
    (2:ℝ)^steps x ≤ √x := by
  have hf : (steps x:ℝ) ≤ log x/8 := Nat.floor_le (by linarith)
  have hfl : log x/16 ≤ steps x := by unfold steps; linarith [Nat.lt_floor_add_one (log x/8)]
  refine ⟨Nat.floor_pos.mpr (by linarith),hfl,by linarith,?_⟩
  rw [←log_le_log_iff (by positivity) (by positivity),log_pow, log_sqrt hx.le]
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  nlinarith [Nat.cast_nonneg (α:=ℝ) (steps x)]

lemma width_small :
    ∀ᶠ x : ℝ in atTop,
      (80 * log x) * ((1 + log x ^ 2) * (2^steps x * log x ^ 6)) ≤ quota*x := by
  have hq := quota_pos
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    (isLittleO_log_rpow_rpow_atTop (9:ℕ) (show (0:ℝ)<1/2 by norm_num)).bound
      (show 0 < quota/160 by positivity)] with x hx hl hs
  have hlp : 0 < log x := by linarith
  rw [Real.rpow_natCast,←sqrt_eq_rpow,norm_eq_abs,abs_of_pos (by positivity),
    norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at hs
  calc
    _ ≤ (80 * log x) * ((2 * log x^2) * (√x * log x^6)) := by
      have he := (steps_properties hx hl).2.2.2
      gcongr
      nlinarith
    _ = 160 * √x * log x^9 := by ring
    _ ≤ 160 * √x * (quota/160 * √x) := by gcongr
    _ = quota*x := by linarith only [congrArg (quota * ·) (sq_sqrt hx.le)]

def shiftFraction := min 1 (quota * lowerC^2 / (32768 * upperC))

lemma shiftFraction_pos : 0 < shiftFraction := by
  have := quota_pos
  have := lowerC_pos
  have := upperC_pos
  unfold shiftFraction; positivity

lemma few_shifts {x : ℝ} (hx : 0 ≤ x) : (⌊shiftFraction*x⌋₊:ℝ) ≤ x := by
  have := shiftFraction_pos
  exact (Nat.floor_le (by positivity)).trans
    (mul_le_of_le_one_left hx (min_le_left _ _))

lemma cancelling_cost {x : ℝ} (hx : 0 < x) :
    (⌊shiftFraction*x⌋₊:ℝ) * (4096*upperC/lowerC^2) ≤ quota*x/8 := by
  have hc := lowerC_pos
  have hC := upperC_pos
  have := shiftFraction_pos
  calc
    _ ≤ shiftFraction*x * (4096*upperC/lowerC^2) := by
      gcongr; exact Nat.floor_le (by positivity)
    _ ≤ quota * lowerC^2 / (32768 * upperC) * x * (4096*upperC/lowerC^2) := by
      gcongr; exact min_le_right _ _
    _ = _ := by field_simp; ring

lemma Band.price_bound_of_cost {x : ℝ} {P : Finset ℕ} (hp : Band P x (quota*x))
    {s : Finset ℕ} (hs : s ⊆ P) {y : ℝ} (hy : cost s ≤ y) :
    price (log x ^ 2) s ≤ (1 + log x ^ 2)*y := by
  have hh : (s.card:ℝ) ≤ cost s := by
    have he : ∀ p ∈ s, (1:ℝ) ≤ log p := by
      intro p hm
      linarith [hp.logs,hp.large_log (hs hm)]
    simpa [cost] using (sum_le_sum he)
  rw [price,add_mul,one_mul]
  exact add_le_add hy (mul_le_mul_of_nonneg_left (hh.trans hy) (sq_nonneg _))

theorem cancelling :
    ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ, Band P x (quota*x) →
      ∃ d : Family, Cancels P ⌊shiftFraction*x⌋₊ d (log x ^ 2) (rate x) (quota*x) := by
  have hc := lowerC_pos
  have hq := quota_pos
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    tendsto_log_atTop.eventually (eventually_ge_atTop (64/lowerC)),width_small]
    with x hx hl hl' hs P hp
  obtain ⟨hj,hj₁,hj₂,_⟩ := steps_properties hx hl
  have hl0 : 0 < log x := by linarith
  have hr : 0 < quota*x := mul_pos hq hx
  have ht : 64 ≤ lowerC * log x ^ 6 := by
    rw [mul_comm,← div_le_iff₀ hc]
    exact hl'.trans (le_self_pow₀ (by linarith) (by decide))
  let y := (2:ℝ)^steps x * log x ^ 6
  have hy : 0 < y := by unfold y; positivity
  have hb : (1+log x^2)*y ≤ quota*x/2 := by
    have he : 2 ≤ 80*log x := by linarith
    have hu := mul_le_mul_of_nonneg_right he (show 0 ≤ (1+log x^2)*y by positivity)
    have hm := hu.trans hs
    linarith only [hm]
  have ha : y ≤ quota*x := (le_mul_of_one_le_left hy.le
    (show 1 ≤ 1 + log x ^ 2 by linarith [sq_nonneg (log x)])).trans (hb.trans (by linarith))
  have H := hp.layers (sq_nonneg _) le_rfl hj le_rfl ha
  have hb0 : 0 < rate x := by unfold rate; positivity
  refine ⟨_,H.bad hj₁ hj₂ ht hr hb0 ?_ (cancelling_cost hx)⟩
  intro s hsub hcost
  have hw := hp.price_bound_of_cost hsub hcost
  refine ⟨hw.trans hb, (mul_le_mul_of_nonneg_left hw hb0.le).trans ?_⟩
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ hr,one_mul]
  exact hs

end
end Goldbach.Weights
