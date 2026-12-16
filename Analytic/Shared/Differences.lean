import Goldbach.Shared.Left
import Analytic.PreSieve

/-! # Prime divisors of a nonzero difference

Dyadic shells down to the wheel cutoff cost O(log log x / log x).
Above x we bound the number of factors using the size of the difference.
Here x = log X, and X bounds the absolute difference.
-/
namespace Goldbach.Shared
open Filter Real Finset Weights Asymptotics
noncomputable section

variable {x X ε : ℝ} {u : ℕ} {S : SetP}

lemma shell_bound (hu : 0 < u) (hl : 0 < log x) (hc : log x / 2 ≤ log u)
    (hπ : ∀ n : ℕ, u ≤ n → (n.primeCounting:ℝ) ≤ 4*n / log n) (j : ℕ)
    (hp : Primes S) (hlo : ∀ p ∈ S, u < p) (hhi : ∀ p ∈ S, p ≤ 2^j * u) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ 16*j/log x := by
  induction j generalizing S with
  | zero =>
    have hse : S = ∅ := eq_empty_of_forall_notMem (fun p h =>
      (hlo p h).not_ge (by simpa using hhi p h))
    simp [hse]
  | succ j ih =>
    let m := 2^j*u
    have hm : u ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
    have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
    have hm' : 0 < (m:ℝ) := hu'.trans_le (Nat.cast_le.mpr hm)
    let T := S.filter (fun p => ¬p ≤ m)
    have hsub : T ⊆ (2*m).primesLE := by
      intro p ht
      have hs := (mem_filter.mp ht).1
      exact Nat.mem_primesLE.mpr ⟨by simpa [m,pow_succ',mul_assoc] using hhi p hs,hp _ hs⟩
    have hc' : (T.card:ℝ) ≤ 16*m/log x := by
      apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
      rw [Nat.primesLE_card_eq_primeCounting]
      have hm2 : u ≤ 2*m := by omega
      apply (hπ _ hm2).trans
      have hh := hc.trans (log_le_log hu' (Nat.cast_le.mpr hm2))
      rw [div_le_div_iff₀ (by linarith) hl]
      push_cast at *
      nlinarith [mul_le_mul_of_nonneg_left hh hm'.le]
    have htail : (∑ p ∈ T, 1/(p:ℝ)) ≤ 16/log x := by
      calc
        _ ≤ ∑ _p ∈ T, 1/(m:ℝ) := sum_le_sum fun p ht =>
          one_div_le_one_div_of_le hm' (Nat.cast_le.mpr (le_of_not_ge (mem_filter.mp ht).2))
        _ = (T.card:ℝ)/m := by rw [sum_const,nsmul_eq_mul,mul_one_div]
        _ ≤ _ := by rw [div_le_iff₀ hm']; convert hc' using 1; ring
    have he := ih (hp.sub (filter_subset (fun p => p ≤ m) S))
      (fun p h => hlo p (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    rw [←sum_filter_add_sum_filter_not S (fun p => p ≤ m)]
    apply (add_le_add he htail).trans_eq
    push_cast; ring

lemma dyadic_count {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ j : ℕ, x ≤ ((2^j * screen x : ℕ):ℝ) ∧
      (16*j+1)/log x ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100/ε)),
    (isLittleO_pow_log_id_atTop (n:=2)).bound (show (0:ℝ)<1/2 by norm_num),
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound (show 0 < ε/128 by positivity))]
    with x hx hl hε h₂ hh
  have hl0 : 0 < log x := by linarith
  have hl1 := log_nonneg (show 1 ≤ log x by linarith)
  rw [id_eq,norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_eq_abs,abs_of_pos hx] at h₂
  rw [id_eq,norm_eq_abs,abs_of_nonneg hl1,norm_eq_abs,abs_of_pos hl0] at hh
  have hu : 2*log x ^ 2 ≤ x := by linarith
  let j := ⌈2+4*log (log x)⌉₊
  have hj : 2+4*log (log x) ≤ j := Nat.le_ceil _
  have hj' : (j:ℝ) < 2+4*log (log x)+1 := Nat.ceil_lt_add_one (by linarith)
  have hlog : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have hp : 2*log x ^ 2 ≤ (2:ℝ)^j := by
    rw [←log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast
    nlinarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  refine ⟨j,?_,?_⟩
  · push_cast
    exact le_trans (by field_simp; exact le_rfl : x ≤ 2*log x ^ 2 * (x/(2*log x ^ 2)))
      (mul_le_mul hp (screen_lower hu hl0) (by positivity) (by positivity))
  rw [div_le_iff₀ hl0]
  linarith [(div_le_iff₀ he).mp hε]

lemma log_sum_divisor {m : ℕ} (hp : Primes S) (hd : ∀ p ∈ S, p ∣ m)
    (hm : 0 < m) (hb : (m:ℝ) ≤ X) :
    ∑ p ∈ S, log p ≤ log X := by
  have hs : S ⊆ m.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨hp _ h,hd _ h,hm.ne'⟩
  have hl : period S ≤ m := Nat.le_of_dvd hm ((per_dvd hs).trans (Nat.prod_primeFactors_dvd m))
  have hh := log_le_log (by exact_mod_cast hp.pos : 0 < (period S:ℝ))
    ((Nat.cast_le.mpr hl).trans hb)
  rwa [period,Nat.cast_prod,log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)] at hh

theorem reciprocal_small (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 0 < screen x → log x/2 ≤ log (screen x) →
      ∀ S : SetP, Primes S → (∀ p ∈ S, screen x < p) → (∑ p ∈ S, log p) ≤ x →
        (∑ p ∈ S, 1/(p:ℝ)) ≤ ε := by
  filter_upwards [dyadic_count he,Analytic.pi_upper,eventually_gt_atTop (1:ℝ)]
    with x hj hπ hx hu hc S hp hlo hsum
  obtain ⟨j,hj,hj'⟩ := hj
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hi := shell_bound hu hl hc hπ j (hp.sub (filter_subset (fun p : ℕ => (p:ℝ) ≤ x) S))
    (fun _ h => hlo _ (mem_filter.mp h).1)
    (fun _ h => Nat.cast_le.mp ((mem_filter.mp h).2.trans hj))
  let T := S.filter (fun p : ℕ => ¬(p:ℝ) ≤ x)
  have htail : (∑ p ∈ T, 1/(p:ℝ)) ≤ 1/log x := by
    calc
      _ ≤ ∑ p ∈ T, log p/(x*log x) := by
        apply sum_le_sum
        intro p h
        have h₀ : x ≤ (p:ℝ) := le_of_not_ge (mem_filter.mp h).2
        rw [div_le_div_iff₀ (hx0.trans_le h₀) (by positivity),one_mul,mul_comm (log p)]
        exact mul_le_mul h₀ (log_le_log hx0 h₀) hl.le (by positivity)
      _ ≤ x/(x*log x) := by
        rw [←sum_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
          log_natCast_nonneg _)).trans hsum
      _ = _ := by field_simp
  rw [←sum_filter_add_sum_filter_not S (fun p : ℕ => (p:ℝ) ≤ x)]
  exact (add_le_add hi htail).trans (by rwa [←add_div])

end
end Goldbach.Shared
