import Goldbach.Strings.Bans
import Analytic.Shared.Differences

/-! # Using a dense set of smooth differences at the required scale -/
namespace Goldbach.Strings
open Finset Filter Real Weights
noncomputable section

variable {X c τ : ℝ} {B K d n : ℕ}

lemma few_large_factors (hK : 0 < K) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℕ, (t:ℝ) ≤ H X →
      (∑ p ∈ primeSlice (screen (log X)) t, 1/(p:ℝ)) ≤ 1/(8*K) := by
  have he : 0 < 1/(8*(K:ℝ))/2 := by positivity
  filter_upwards [tendsto_log_atTop.eventually (Shared.dyadic_count he),
    tendsto_log_atTop.eventually Analytic.pi_upper,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),large_logs,
    tendsto_log_atTop.eventually ((isLittleO_pow_log_id_atTop (n:=2)).bound
      (show (0:ℝ)<1/2 by norm_num)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 12),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (isLittleO_log_id_atTop.bound (show (0:ℝ)<1/8 by norm_num))]
    with X hd hπ hx hl ht hL hlog t hb
  let x := log X
  let u := screen x
  have hx0 : 0 < x := by unfold x; linarith
  change 12 ≤ log x at hL
  have hl0 : 0 < log x := by linarith
  change ‖log x ^ 2‖ ≤ 1/2 * ‖x‖ at ht
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_eq_abs,abs_of_pos hx0] at ht
  have ht' : 2 * log x ^ 2 ≤ x := by linarith
  change ‖log (log x)‖ ≤ 1/8 * ‖log x‖ at hlog
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos hl0] at hlog
  have hu := screen_pos hx0 ht' hl0
  have hs := screen_log hx0 hL (by linarith [le_abs_self (log (log x))]) ht'
  obtain ⟨j,hj,hj'⟩ := hd
  have hj₀ : x ≤ (2:ℝ)^j * u := by simpa [x,u] using hj
  have hj₁ : log x^2 ≤ (2:ℝ)^j := by
    have he' := hj₀.trans (mul_le_mul_of_nonneg_left (screen_upper hx0.le) (by positivity))
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at he'
    exact le_of_mul_le_mul_right (by linarith only [he']) hx0
  have hupper : t ≤ 2^(j+j) * u := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply hb.trans
    apply (span_upper hx0.le hl.2.2.1).trans
    push_cast
    exact (mul_le_mul hj₀ hj₁ (sq_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have h := Shared.shell_bound hu hl0 hs hπ (j+j) (slice_primes u t)
    (fun _ h => (mem_primeSlice.mp h).2.1)
    (fun _ h => (mem_primeSlice.mp h).2.2.trans hupper)
  apply h.trans
  change (16*(j:ℝ)+1)/log x ≤ _ at hj'
  push_cast
  rw [div_le_iff₀ hl0]
  linarith [(div_le_iff₀ hl0).mp hj']

lemma choose_scale (hB : 0 < B) (hK : 0 < K) (_ht : 0 < τ)
    (hd : 0 < d) (hh : 0 < H X) (hc : c ≤ τ / (32*K*B))
    (h : (d:ℝ) ≤ c*H X) :
    ∃ j : ℕ, 16*K ≤ 2^j ∧
      τ/2 * H X ≤ (↑(B*d*2^j:ℕ):ℝ) ∧ (↑(B*d*2^j:ℕ):ℝ) ≤ τ * H X ∧
      c*H X*(16*K) ≤ (↑(B*d*2^j:ℕ):ℝ) ∧ τ/(2*B) * (H X/d) ≤ (↑(2^j:ℕ):ℝ) := by
  have hB' : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hc) hh.le
  have h₂ : (d:ℝ) * (32*K*B) ≤ τ*H X :=
    (mul_le_mul_of_nonneg_right h (by positivity)).trans (by linarith only [h₁])
  have h₃ : 32*(K:ℝ) ≤ τ*H X / (B*d) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [h₂]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show 1 ≤ τ*H X / (B*d) by linarith)
    (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ] at hj'
  have hl := (div_lt_iff₀ (by positivity)).mp hj'
  have hc0 : 0 < c := pos_of_mul_pos_left (hd'.trans_le h) hh.le
  refine ⟨j,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show 16*(K:ℝ) ≤ 2^j by linarith)
  · push_cast; linarith only [hl]
  · push_cast; linarith only [(le_div_iff₀ (by positivity)).mp hj]
  · push_cast
    linarith only [hl,h₁,le_mul_of_one_le_right
      (show 0 ≤ c*H X*(16*K) by positivity) hB']
  push_cast
  field_simp
  linarith only [hl]

lemma count_scaled (hB : 0 < B) (ht : 0 < τ) (hd : 0 < d) (hh : 0 < H X)
    (hc : c ≤ (τ/(2*B))^n / multiplicity K)
    {y z : ℝ} (hy : τ/(2*B) * (H X/d) ≤ y) (hz : y^n ≤ multiplicity K * z) :
    c * (H X/d)^n ≤ z := by
  have hb := multiplicity_pos K
  apply le_of_mul_le_mul_left _ hb
  apply le_trans _ hz
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hy n)
  rw [mul_pow,←mul_assoc,mul_comm (multiplicity K)]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mp hc) (by positivity)

end
end Goldbach.Strings
