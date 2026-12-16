import Analytic.Weights.Limits
import Analytic.Weights.LocalScale
import Analytic.Weights.Reduction

/-! # Supply all the data for the two one-dimensional sieve estimates -/

namespace Goldbach.Weights
open Real Finset Filter Asymptotics _root_.Goldbach.Fourier
noncomputable section

def available (Z : ℝ) (Q : ℕ) := (⌊Z^32⌋₊).primesLE.filter (fun p => ¬p ∣ Q)
def highPrimes (x : ℝ) (P : Finset ℕ) := P.filter (fun p : ℕ => x^40 < (p:ℝ))

variable {X x Z : ℝ} {Q k A p : ℕ} {P : Finset ℕ}

lemma available_iff : p ∈ available Z Q ↔ p.Prime ∧ (p:ℝ) ≤ Z^32 ∧ ¬p ∣ Q := by
  simp only [available,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (by positivity : 0 ≤ Z^32)]
  tauto

lemma high_sub : highPrimes x P ⊆ P := filter_subset _ _
lemma high_min (h : p ∈ highPrimes x P) : x^40 < (p:ℝ) := (mem_filter.mp h).2

lemma high_band {u : ℕ} (h : Band P x (quota*x) u) : Band (highPrimes x P) x (quota*x) u :=
  ⟨h.screen_le,h.huge,h.logs,h.cut,h.limit,h.primes.sub high_sub,
    fun p hp => h.above p (high_sub hp), fun p hp h₁ h₂ =>
    mem_filter.mpr ⟨h.cover p hp h₁ h₂,h₁⟩⟩

lemma Wide.totient (w : Wide k x) (hq : 0 < wheel x A) :
    log x/2 ≤ totRatio (wheel x A) := by
  rw [totRatio,←euler_totient hq]
  apply (w.cut.trans (euler_lower _)).trans
  apply euler_mono (show Primes (wheel x A).primeFactors from
    fun _ hp => Nat.prime_of_mem_primeFactors hp)
  intro p h
  obtain ⟨hp,hm⟩ := Nat.mem_primesLE.mp h
  exact Nat.mem_primeFactors.mpr ⟨hm,(hm.dvd_primorial_iff.mpr hp).trans (dvd_mul_left _ _),hq.ne'⟩

lemma Wide.ambient (w : Wide k x) (hA : 0 < A) (ha : (A:ℝ) ≤ x^4)
    (hz : exp (quota*x) ≤ Z^32) :
    Band (available Z (wheel x A)) x (quota*x) := by
  have hx1 : 1 ≤ x := by linarith [w.huge]
  have hxl : 0 ≤ x := by linarith
  have hu : (screen x:ℝ) ≤ x :=
    (screen_upper hxl).trans (div_le_self hxl (by nlinarith [w.logx]))
  refine ⟨hu,by linarith [w.huge],w.logx,w.cut,mul_le_of_le_one_left hxl quota_le,
    fun p h => (available_iff.mp h).1,?_,?_⟩
  · intro p hp
    obtain ⟨hp,_,hd⟩ := available_iff.mp hp
    exact lt_of_not_ge fun h => hd ((hp.dvd_primorial_iff.mpr h).trans (dvd_mul_left _ _))
  intro p hp h₁ h₂
  refine available_iff.mpr ⟨hp,h₂.trans hz,?_⟩
  intro hd
  rcases hp.dvd_mul.mp hd with h|h
  · have he := (Nat.cast_le.mpr (Nat.le_of_dvd hA h)).trans ha
    exact h₁.not_ge (he.trans (pow_le_pow_right₀ hx1 (by decide)))
  have he := (Nat.cast_le.mpr (hp.dvd_primorial_iff.mp h)).trans hu
  exact h₁.not_ge (he.trans (le_self_pow₀ hx1 (by decide)))

lemma Wide.harmonic (w : Wide k (log X)) (M : Margins X Z) (Q : ℕ) :
    ∑ p ∈ available Z Q, v p ≤ 4*log (log X) := by
  have hz : 2 ≤ ⌊Z^32⌋₊ := Nat.le_floor (by
    push_cast
    exact (by linarith [M.z] : 2 ≤ Z).trans (le_self_pow₀ M.Z1 (by decide)))
  have hn : 0 < (⌊Z^32⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊Z^32⌋₊ by omega)
  have ht : log ⌊Z^32⌋₊ ≤ log X :=
    log_le_log hn ((Nat.floor_le (by positivity)).trans (M.pow_le_X (by decide)))
  exact v_sum_bound (filter_subset _ _) w.logx M.loglow hz ht

/-- Additional properties for the shared-pair and string variants. -/
structure Tuned (m : ℕ) (D : Design) (X : ℝ) (Q : ℕ) : Prop where
  push : 1000*((m:ℝ)+1)*D.x ≤ (D.k:ℝ)*Row.ratio D Q
  ambient : Band D.P (log X) (quota*log X)
  high : D.B = highPrimes (log X) D.P
  harmonic : (∑ p ∈ D.P, v p) ≤ 4*log (log X)

/-- The number of desired primes may be any fixed natural number.
The choices of k and the loss function precede X and A. -/
theorem tuned_designs (m : ℕ) :
    ∃ (k : ℕ) (L : ℝ → ℝ), m+2 ≤ k ∧ L =o[atTop] log ∧
      ∀ᶠ X : ℝ in atTop, ∀ A : ℕ, 0 < A → (A:ℝ) ≤ H X →
        ∃ D : Design, D.k = k ∧ D.h = ⌊shiftFraction * log X⌋₊ ∧
          Tuned m D X (wheel (log X) A) ∧
          Setup D X (scale X) (exp (L X)) (wheel (log X) A) := by
  obtain ⟨k,hk,hgain⟩ := boosting m
  refine ⟨k,overhead k ∘ log,hk,(overhead_small k).comp_tendsto tendsto_log_atTop,?_⟩
  filter_upwards [margins_eventually,H_upper,
    tendsto_log_atTop.eventually (eventually_wide k),tendsto_log_atTop.eventually hgain,
    tendsto_log_atTop.eventually cancelling,tendsto_log_atTop.eventually (local_sizes k)]
    with X M hh w hg hc hl A hA ha
  let x := log X
  let Z := scale X
  let Q := wheel x A
  let P := available Z Q
  let B := highPrimes x P
  have hq : 0 < Q := Nat.mul_pos hA (primorial_pos _)
  have hZ : Z = exp (64*(quota*x)) := scale_log M.Xpos
  have hZ' : exp (quota*x) ≤ Z^32 := by
    have h : quota*x ≤ 64*(quota*x) := by linarith [show 2 ≤ quota*x from w.gap]
    exact (exp_le_exp.mpr h).trans (hZ ▸ le_self_pow₀ M.Z1 (by decide))
  have hax : (A:ℝ) ≤ x^4 := ha.trans hh
  have hp : Band P x (quota*x) := w.ambient hA hax hZ'
  have hB : Band B x (quota*x) := high_band hp
  have hv : ∑ p ∈ P, v p ≤ 4*log x := w.harmonic M Q
  have henv : LocalScale P B k x := hl P B hp.primes high_sub
    (fun _ h => hp.large_log h) (fun _ h => high_min h) hv
  obtain ⟨a,hgood,hpush⟩ := hg P hp (totRatio Q) (w.totient hq)
  obtain ⟨d,hbad⟩ := hc B hB
  let D : Design := ⟨P,B,k,⌊shiftFraction*x⌋₊,x,quota*x,log x ^ 2,rate x,a,d,
    henv,few_shifts w.pos.le,hgood,hbad,exponential_tail w.pos⟩
  have hm : (Q:ℝ) * exp (4*(quota*x)) ≤ Z :=
    (w.mod_bound hA hax).trans_eq hZ.symm
  have hqz : (Q:ℝ) ≤ Z := (le_mul_of_one_le_right (Nat.cast_nonneg Q)
    (one_le_exp (by have h : 2 ≤ quota*x := w.gap; linarith : 0 ≤ 4*(quota*x)))).trans hm
  have hs : x^4 ≤ Z := by
    apply le_trans _ M.logs
    change x^4 ≤ 16200*x^4
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have h₀ : H₀ X ≤ x^4 := w.h₀
  have tune : Tuned m D X Q := ⟨hpush,hp,rfl,hv⟩
  have hpush' : 1000*x ≤ (k:ℝ)*(totRatio Q * (gain P a ^ 2 / mass P a)) := by
    apply le_trans _ hpush
    have hx0 : 0 < x := w.pos
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  refine ⟨D,rfl,rfl,tune,M,hq,hqz,rfl,w.huge,by exact le_trans (by norm_num : (10:ℝ) ≤ 12) w.logx,
    show 2 ≤ k by omega,w.kle,hh.trans hs,h₀.trans hs,le_rfl,hp.limit,hm,(w.cost_bound hA hax).trans_eq hZ.symm,
    fun p h => (available_iff.mp h).2.2,fun p h => (available_iff.mp h).2.1,
    fun p h => hp.large_log h,?_,?_,?_,w.allowance hA hax,hpush'⟩
  · intro p h he
    exact or_iff_not_imp_right.mpr fun hn => available_iff.mpr ⟨h,he,hn⟩
  · intro p h
    apply lt_of_le_of_lt _ (w.farther (high_min h))
    exact mul_le_mul_of_nonneg_left (max_le hh h₀) (by norm_num)
  apply hv.trans
  change 4*log x ≤ 8*x/log x
  rw [le_div_iff₀ w.logs]
  have ht : 2*log x^2 ≤ x := w.tiny
  nlinarith [sq_nonneg (log x)]

theorem designs_exist : DesignsExist := by
  obtain ⟨k,L,hk,hL,hs⟩ := tuned_designs 0
  refine ⟨k,shiftFraction,L,hk,shiftFraction_pos,hL,?_⟩
  filter_upwards [hs] with X h A hA ha
  obtain ⟨D,he,he',_,hD⟩ := h A hA ha
  exact ⟨D,he,he',hD⟩

end
end Goldbach.Weights
