import Analytic.Weights.Completion

/-! # Splitting the rational phase over the prime columns -/
namespace Goldbach.Weights
open Finset _root_.Goldbach.Fourier OAI.Problem337.MinorArc
noncomputable section

lemma wave_one (r : ℚ) (n : ℕ) : wave r n = 1 ↔ r.den ∣ n := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (e_one_iff _).mp h
    by_contra hn
    have hnd : ¬ (r.den:ℤ) ∣ (n:ℤ) := by exact_mod_cast hn
    have he := rational_multiple_separation r n k hnd
    rw [Int.cast_natCast,hk,sub_self,abs_zero] at he
    have := r.den_pos
    exact (by positivity : (0:ℝ)<1/r.den).not_ge he
  intro h
  simpa only [wave,Nat.cast_zero,mul_zero,e0] using
    e_modEq (r:=r) dvd_rfl h.modEq_zero_nat

lemma wave_add (α : ℝ) (a b : ℕ) : wave α (a+b) = wave α a * wave α b := by
  rw [wave,wave,wave,Nat.cast_add,mul_add,e_add]

lemma sum_wave (α : ℝ) (a : ℕ) (ha : wave α a = 1) (h : e α ≠ 1) :
    ∑ j ∈ range a, wave α j = 0 := by
  have hv : ∀ i : ℕ, wave α i = e α ^ i := fun i => OAI.Problem337.VaughanBilinear.phase_nat_mul α i
  rw [hv] at ha
  simp_rw [hv]
  rw [geom_sum_eq h,ha,sub_self,zero_div]

lemma complete_vanish {w : Law} {M : ℕ} {r : ℚ} {f : ℕ → ℝ}
    (h : ¬r.den ∣ M) (hf : Periodic f M)
    (hw : ∀ n, w.accepts M n → w.accepts r.den n) :
    complete w M f r = 0 := by
  have he : wave ((r:ℝ)*M) r.den = 1 := by
    have := (wave_one r (M*r.den)).mpr (dvd_mul_left _ _)
    simpa [wave,mul_assoc] using this
  have hn : e ((r:ℝ)*M) ≠ 1 := fun hh => h ((wave_one r _).mp hh)
  have hz := sum_wave _ _ he hn
  rw [complete,Law.mean, Law.region,sum_filter,blocks]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro i _
  have hs (j : ℕ) : i + M*j ≡ i [MOD M] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have ha (j : ℕ) : w.accepts (M*r.den) (i+M*j) ↔ w.accepts M i := by
    rw [Law.accepts_mul, and_iff_left_of_imp (hw _), w.accepts_congr (hs j)]
  have hr (j : ℕ) : wave r (i+M*j) = wave r i * wave ((r:ℝ)*M) j := by
    rw [wave_add]; simp only [wave,Nat.cast_mul,mul_assoc]
  by_cases hacc : w.accepts M i
  · calc
      _ = (wave r i * (f i:ℂ)) * ∑ j ∈ range r.den, wave ((r:ℝ)*M) j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [ite_eq_left ((ha j).mpr hacc),hf _ _ (hs j),hr]; ring
      _ = _ := by rw [hz,mul_zero]
  exact sum_eq_zero fun j _ => ite_eq_right (fun he => hacc ((ha j).mp he))

lemma accepts_den {L : Line} (hl : L.A.Coprime L.Q) {M d : ℕ}
    (hd : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ M ∨ p ∣ L.Q)
    (n : ℕ) (h : (Law.prime L hl).accepts M n) : (Law.prime L hl).accepts d n := by
  apply Nat.coprime_of_dvd
  intro p hp hpd
  apply hp.coprime_iff_not_dvd.mp
  rcases hd _ hp hpd with hm|hq
  · exact Nat.Coprime.of_dvd_left hm h
  have ha : (L.val n).Coprime L.Q := (Nat.add_modEq_left_iff.mpr (dvd_mul_right L.Q n)).gcd_eq.trans hl
  exact (ha.of_dvd_right hq).symm

structure Twist (P : Finset ℕ) (r : ℚ) (χ : ℕ → ℕ → ℂ) : Prop where
  product : ∀ n, wave r n = charProduct P χ n
  unit : ∀ p ∈ P, ∀ n, ‖χ p n‖ = 1
  trivial : ∀ p ∈ P, ¬ p ∣ r.den → χ p = (fun _ => 1)
  zero : ∀ p ∈ P, p ∣ r.den → ∑ n ∈ range p, χ p n = 0

lemma twist_exists {P : Finset ℕ} (hp : Primes P) {r : ℚ} (hd : r.den ∣ period P) :
    ∃ χ, Twist P r χ := by
  obtain ⟨E,hE,hes⟩ := hp.idempotents
  let χ := fun p i => wave r (E p * i)
  have hstep : ∀ p ∈ P, ∀ n, χ p (n%p) = χ p n := by
    intro p h n
    have he := ((Nat.mod_modEq n p).mul_left' (E p)).of_dvd (hd.trans (hE p h).2)
    exact e_modEq dvd_rfl he
  refine ⟨χ,?_,fun _ _ _ => norm_e _,?_,?_⟩
  · intro n
    have hmul : (∑ p ∈ P, E p * n) ≡ n [MOD period P] := by
      rw [←sum_mul]
      simpa only [one_mul] using hes.mul_right n
    have he : wave r n = wave r (∑ p ∈ P, E p * n) := e_modEq hd hmul.symm
    rw [he,charProduct]
    apply Eq.trans (b := ∏ p ∈ P, χ p n)
    · change wave r (∑ p ∈ P, E p * n) = ∏ p ∈ P, wave r (E p * n)
      clear he hmul hstep χ hes hE hd hp
      induction P using Finset.induction_on with
      | empty => simp [wave]
      | @insert p P hn ih => rw [sum_insert hn,prod_insert hn,wave_add,ih]
    exact prod_congr rfl fun p h => (hstep p h n).symm
  · intro p h hn
    have hc := ((hp p h).coprime_iff_not_dvd.mpr hn).symm
    have he := hc.dvd_of_dvd_mul_right (hd.trans (hE p h).2)
    exact funext fun i => (wave_one ..).mpr (dvd_mul_of_dvd_left he i)
  intro p h hd'
  have hne : e ((r:ℝ)*E p) ≠ 1 := by
    intro he
    have hdv := hd'.trans ((wave_one r (E p)).mp he)
    exact (hp _ h).not_dvd_one (((hE p h).1.dvd_iff dvd_rfl).mp hdv)
  have hper : wave ((r:ℝ)*E p) p = 1 := by
    simpa [wave,mul_assoc] using (wave_one r _).mpr (hd.trans (hE p h).2)
  simpa [χ,wave,mul_assoc] using sum_wave _ _ hper hne

lemma Twist.local_sum {P : Finset ℕ} {r : ℚ} {χ : ℕ → ℕ → ℂ} (h : Twist P r χ)
    (hp : Primes P) (w : Law) (p : ℕ) (h₁ : p ∈ P) (hd : p ∣ r.den) :
    ‖∑ n ∈ w.region p, χ p n‖ ≤ 1 := by
  have hs := h.zero _ h₁ hd
  cases w with
  | ordinary => simp [Law.ordinary_region,hs]
  | prime L hl =>
    by_cases hx : p ∣ L.Q
    · rw [Law.region_full _ _ hx,hs]; simp
    obtain ⟨a,ha,he⟩ := Law.region_prime L hl (hp p h₁) hx
    rw [he,sum_erase_eq_sub (mem_range.mpr ha),hs,zero_sub,norm_neg,h.unit p h₁]

end
end Goldbach.Weights
