import Analytic.Sharp.Profiles
import Analytic.Weights.Supply

/-! # Sieve data for a fixed logarithmic loss exponent -/
namespace Goldbach.Sharp
open Real Finset Filter Asymptotics Weights _root_.Goldbach.Fourier
noncomputable section

variable {x X Z : ℝ} {p A k : ℕ}

lemma Cutoff.mod_le (c : Cutoff p x) (A : ℕ) :
    wheel p x A ≤ Goldbach.wheel x A := by
  apply Nat.mul_le_mul_left
  apply primorial_mono
  exact Nat.floor_mono (div_le_div_of_nonneg_left c.pos.le (sq_pos_of_pos c.logs_pos)
    (pow_le_pow_right₀ (by linarith [c.logs]) c.order))

lemma Cutoff.totient (c : Cutoff p x) (hq : 0 < wheel p x A) :
    log x/2 ≤ totRatio (wheel p x A) := by
  rw [totRatio,←euler_totient hq]
  apply (c.height.trans (euler_lower _)).trans
  apply euler_mono (show Primes (wheel p x A).primeFactors from
    fun _ hp => Nat.prime_of_mem_primeFactors hp)
  intro q h
  obtain ⟨hp,hm⟩ := Nat.mem_primesLE.mp h
  exact Nat.mem_primeFactors.mpr ⟨hm,(hm.dvd_primorial_iff.mpr hp).trans (dvd_mul_left _ _),hq.ne'⟩

/-- The preliminary modulus may exceed the width of a row. Only
the size of the whole wheel and of its prime factors enters the sieve. -/
structure Permissible (p : ℕ) (x : ℝ) (A : ℕ) : Prop where
  pos : 0 < A
  prime : ∀ q : ℕ, q.Prime → q ∣ A → (q:ℝ) ≤ x^4
  bound : log (wheel p x A) ≤ 8 * step p x

lemma Permissible.room (h : Permissible p x A) (c : Cutoff p x) (w : Wide k x) :
    10000 * (wheel p x A:ℝ) * x * exp (capLog k x) ≤ exp (overhead k x) := by
  have hsmall : step p x ≤ x / log x^2 := div_le_div_of_nonneg_left c.pos.le
    (sq_pos_of_pos c.logs_pos) (pow_le_pow_right₀ (by linarith [c.logs]) c.order)
  have hq : 0 < (wheel p x A:ℝ) := by exact_mod_cast Nat.mul_pos h.pos (primorial_pos _)
  have hle : (wheel p x A:ℝ) ≤ exp (2*wheelLoss x) := by
    apply (log_le_iff_le_exp hq).mp
    unfold wheelLoss
    linarith [c.logs,h.bound]
  rw [overhead,exp_add,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<10000),exp_log w.pos]
  have := w.pos
  gcongr

lemma Cutoff.ambient (c : Cutoff p x) (w : Wide k x) (ha : Permissible p x A)
    (hz : exp (quota*x) ≤ Z^32) :
    Weights.Band (available Z (wheel p x A)) x (quota*x) (cut p x) := by
  have hx1 : 1 ≤ x := by linarith [w.huge]
  refine ⟨c.small,by linarith [w.huge],w.logx,c.height,mul_le_of_le_one_left c.pos.le quota_le,
    fun q h => (available_iff.mp h).1,?_,?_⟩
  · intro q h
    obtain ⟨hp,_,hd⟩ := available_iff.mp h
    exact lt_of_not_ge fun h => hd ((hp.dvd_primorial_iff.mpr h).trans (dvd_mul_left _ _))
  intro q hp h₁ h₂
  refine available_iff.mpr ⟨hp,h₂.trans hz,?_⟩
  intro hd
  rcases hp.dvd_mul.mp hd with h|h
  · have he := ha.prime _ hp h
    exact h₁.not_ge (he.trans (pow_le_pow_right₀ hx1 (by decide)))
  have he := (Nat.cast_le.mpr (hp.dvd_primorial_iff.mp h)).trans c.small
  exact h₁.not_ge (he.trans (le_self_pow₀ hx1 (by decide)))

theorem supply_any (hp : 2 ≤ p) :
    ∃ (k : ℕ) (L : ℝ → ℝ), 2 ≤ k ∧ L =o[atTop] log ∧
      ∀ᶠ X : ℝ in atTop, ∀ A : ℕ, Permissible p (log X) A →
        ∃ D : Design, D.k = k ∧ D.h = ⌊shiftFraction * log X⌋₊ ∧
          D.B = highPrimes (log X) D.P ∧ TunedPrice D p ∧
          Setup D X (scale X) (exp (L X)) (wheel p (log X) A) := by
  obtain ⟨k,hk,hgain⟩ := boost_at 0 p
  refine ⟨k,overhead k ∘ log,hk,(overhead_small k).comp_tendsto tendsto_log_atTop,?_⟩
  filter_upwards [margins_eventually,H_upper,tendsto_log_atTop.eventually (eventual_cutoff hp),
    tendsto_log_atTop.eventually (eventually_wide k),tendsto_log_atTop.eventually hgain,
    tendsto_log_atTop.eventually (cancel_at p),tendsto_log_atTop.eventually (local_sizes k),
    tendsto_log_atTop.eventually (step_dominates p (show 0 < (16*k + 4*exp (4*k):ℝ) by positivity))]
    with X M hh c w hg hc hl height A ha
  let x := log X
  let Z := scale X
  let Q := wheel p x A
  let P := available Z Q
  let B := highPrimes x P
  have hq : 0 < Q := Nat.mul_pos ha.pos (primorial_pos _)
  have hZ : Z = exp (64*(quota*x)) := scale_log M.Xpos
  have hZ' : exp (quota*x) ≤ Z^32 := by
    have h : quota*x ≤ 64*(quota*x) := by linarith [show 2 ≤ quota*x from w.gap]
    exact (exp_le_exp.mpr h).trans (hZ ▸ le_self_pow₀ M.Z1 (by decide))
  have hP : Weights.Band P x (quota*x) (cut p x) := c.ambient w ha hZ'
  have hB : Weights.Band B x (quota*x) (cut p x) := high_band hP
  have hv : ∑ q ∈ P, v q ≤ 4*log x := w.harmonic M Q
  have henv : LocalScale P B k x := hl P B hP.primes high_sub
    (fun _ h => hP.large_log h) (fun _ h => high_min h) hv
  obtain ⟨a,hgood,hpush⟩ := hg P hP (totRatio Q) (c.totient hq)
  obtain ⟨d,hbad⟩ := hc B hB
  let D : Design := ⟨P,B,k,⌊shiftFraction*x⌋₊,x,quota*x,log x ^ (p+2),rate x,a,d,
    henv,few_shifts w.pos.le,hgood,hbad,exponential_tail w.pos⟩
  have hroom : 10000 * (Q:ℝ) * x * exp (capLog k x) ≤ exp (overhead k x) :=
    ha.room c w
  have hq' : (Q:ℝ) ≤ exp (quota*x) := by
    have := w.logs
    have := w.pos
    have he : 1 ≤ exp (capLog k x) := one_le_exp (by unfold capLog; positivity)
    apply le_trans _ (hroom.trans (exp_le_exp.mpr w.room))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) he)
    nlinarith [w.huge,Nat.cast_nonneg (α:=ℝ) Q]
  have hm : (Q:ℝ) * exp (4*(quota*x)) ≤ Z := by
    apply (mul_le_mul_of_nonneg_right hq' (exp_pos _).le).trans
    rw [hZ,←exp_add,exp_le_exp]
    linarith [show 2 ≤ quota*x from w.gap]
  have hqz : (Q:ℝ) ≤ Z := (le_mul_of_one_le_right (Nat.cast_nonneg Q)
    (one_le_exp (by have h : 2 ≤ quota*x := w.gap; linarith : 0 ≤ 4*(quota*x)))).trans hm
  have hs : x^4 ≤ Z := by
    apply le_trans _ M.logs
    change x^4 ≤ 16200*x^4
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have h₀ : H₀ X ≤ x^4 := w.h₀
  have hℓ : 1 ≤ log x := by linarith [show 12 ≤ log x from w.logx]
  have hs' : ∑ q ∈ P, v q ≤ 8*x/log x := by
    apply hv.trans
    rw [le_div_iff₀ w.logs]
    have ht : 2*log x^2 ≤ x := w.tiny
    nlinarith [sq_nonneg (log x)]
  have hprice : TunedPrice D p := ⟨c,le_rfl,hv,height,hP.limit,fun _ h => hP.large_log h,hs'⟩
  have h₁ : (↑(1:ℕ):ℝ) ≤ x^4 := by
    rw [Nat.cast_one]
    exact one_le_pow₀ (by linarith [w.huge])
  simp only [Nat.cast_zero,zero_add,mul_one] at hpush
  refine ⟨D,rfl,rfl,rfl,hprice,M,hq,hqz,rfl,w.huge,
    le_trans (by norm_num : (10:ℝ) ≤ 12) w.logx,hk,w.kle,hh.trans hs,h₀.trans hs,
    pow_le_pow_right₀ hℓ (by omega : 2 ≤ p+2),hP.limit,hm,(w.cost_bound Nat.one_pos h₁).trans_eq hZ.symm,
    fun q h => (available_iff.mp h).2.2,fun q h => (available_iff.mp h).2.1,
    fun q h => hP.large_log h,?_,?_,hs',hroom,hpush⟩
  · intro q h he
    exact or_iff_not_imp_right.mpr fun hn => available_iff.mpr ⟨h,he,hn⟩
  intro q h
  apply lt_of_le_of_lt _ (w.farther (high_min h))
  exact mul_le_mul_of_nonneg_left (max_le hh h₀) (by norm_num)

theorem supply (hp : 2 ≤ p) :
    ∃ (k : ℕ) (L : ℝ → ℝ), 2 ≤ k ∧ L =o[atTop] log ∧
      ∀ᶠ X : ℝ in atTop, ∀ A : ℕ, 0 < A → (A:ℝ) ≤ H X →
        ∃ D : Design, D.k = k ∧ D.h = ⌊shiftFraction * log X⌋₊ ∧
          D.B = highPrimes (log X) D.P ∧ TunedPrice D p ∧
          Setup D X (scale X) (exp (L X)) (wheel p (log X) A) := by
  obtain ⟨k,L,hk,hL,h⟩ := supply_any hp
  refine ⟨k,L,hk,hL,?_⟩
  filter_upwards [h,H_upper,tendsto_log_atTop.eventually (eventual_cutoff hp)]
    with X h₀ hh c A hA ha
  exact h₀ A ⟨hA,fun _ _ hd => (Nat.cast_le.mpr (Nat.le_of_dvd hA hd)).trans
    (ha.trans hh),c.mod_log hA (ha.trans hh)⟩

end
end Goldbach.Sharp
