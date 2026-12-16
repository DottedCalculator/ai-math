import Analytic.Weights.Minorant
import Goldbach.Weights.Tolerance

/-! # Complete coefficients of the isolated-prime minorant -/

namespace Goldbach.Weights
open Finset Real _root_.Goldbach.Fourier
noncomputable section

def density (Q : ℕ) : ℝ := (Q.totient:ℝ) / Q

lemma density_pos {Q : ℕ} (hq : 0 < Q) : 0 < density Q :=
  div_pos (by exact_mod_cast Nat.totient_pos.mpr hq) (by positivity)

lemma density_le {Q : ℕ} (hq : 0 < Q) : density Q ≤ 1 :=
  (div_le_one (by exact_mod_cast hq : (0:ℝ)<Q)).mpr (by exact_mod_cast Nat.totient_le _)

namespace Design
variable (D : Design) {I J : Finset ℕ} {L : Line} {r : Flag → ℕ}

def lowerWeight (Q : ℕ) (I J : Finset ℕ) (r : Flag → ℕ) (t : ℕ) :=
  density Q * (8 / D.normal I J) * D.raw I J r t

lemma lower_expansion (Q : ℕ) (hq : 0 < Q) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (r : Flag → ℕ) :
    Expansion (period D.P) D.modLimit (8 * (1+D.x) * D.sumLimit)
      (D.lowerWeight Q I J r) := by
  have hn := D.normal_ge I J
  have hn' := D.normal_pos I J
  apply ((D.raw_expansion hi hj r).scale (density Q * (8 / D.normal I J))).weaken
  rw [abs_of_nonneg (mul_nonneg (density_pos hq).le (by positivity)),mul_assoc (8:ℝ)]
  have hnn := D.env.pos
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (by positivity) (density_le hq)).trans
      (div_le_self (by norm_num) hn)) (mul_nonneg (by linarith) Setup.cost_pos.le)

lemma lower_coeff (hL : L.A.Coprime L.Q) {W : SievePoly}
    (hw : CompatiblePeriod W (period D.P)) (he : W.eval = D.lowerWeight L.Q I J r) (s : ℚ) :
    Fourier.coeff L W s =
      ((8/D.normal I J:ℝ):ℂ) * complete (.prime L hL) (period D.P) (D.raw I J r) s := by
  have h := complete_poly hL D.env.primes.pos hw s
  rw [he] at h
  unfold lowerWeight at h
  rw [complete_mul, Complex.ofReal_mul] at h
  have hd : (density L.Q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (density_pos L.pos).ne'
  apply mul_left_cancel₀ hd
  rw [mul_assoc] at h
  convert h.symm using 1; simp [density]

lemma lower_main (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hL : L.A.Coprime L.Q) (hw : D.Works I J r (.prime L hL)) (hx : 1000 ≤ D.x)
    {W : SievePoly} (hm : CompatiblePeriod W (period D.P))
    (he : W.eval = D.lowerWeight L.Q I J r) : 3/4 ≤ W.main L := by
  have h := D.lower_coeff hL hm he 0
  rw [Fourier.coeff_zero,complete_zero D.env.primes.pos,mean_cast,←Complex.ofReal_mul] at h
  rw [Complex.ofReal_injective h]
  have hpos := D.normal_pos I J
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
  linarith [D.raw_lower hd hi hj hw hx]

lemma raw_period (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) (r : Flag → ℕ) :
    Periodic (D.raw I J r) (period D.P) := by
  intro i j h
  have ha : D.weight I J r i = D.weight I J r j :=
    square_periodic (D.fits hi hj).cols _ _ h
  rw [raw,raw,ha]
  congr 1
  apply sum_congr rfl
  intro k _
  exact square_periodic (D.fits hi ((card_le_card (erase_subset k J)).trans hj)).cols _ _ h

end Design

namespace Setup

variable {D : Design} {X Z V η : ℝ} {Q : ℕ} (S : Setup D X Z V Q)
include S

lemma prime_sqrt (p : ℕ) (hp : p ∈ D.P) : sqrt D.x ≤ (p:ℝ) := by
  have hx := S.x_pos
  rw [←Real.log_le_log_iff (sqrt_pos.mpr hx) (by exact_mod_cast (D.env.primes _ hp).pos),
    Real.log_sqrt hx.le]
  exact S.large p hp

lemma cheap_lower {I J : Finset ℕ} {r : Flag → ℕ} {L : Line}
    (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hη : 0 < η) (ht : Tolerable D.x η)
    (hq : L.Q = Q) (hL : L.A.Coprime L.Q) (hw : D.Works I J r (.prime L hL))
    {W : SievePoly} (hm : CompatiblePeriod W (period D.P))
    (he : W.eval = D.lowerWeight L.Q I J r) : cheap L W Z η := by
  intro s hs
  obtain ⟨hne,hc⟩ := mem_erase.mp hs
  have hden : (s.den:ℝ) ≤ Z^32 := (den_le hc).trans (S.margin.pow_le (by decide))
  have hsup := S.supported hden hL hq
  rw [D.lower_coeff hL hm he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) (D.normal_pos I J))]
  by_cases h : s.den ∣ period D.P
  · have h1 : s.den ≠ 1 := by
      intro h1'
      have hi' := (OAI.Problem337.MinorArc.mem_normalizedCenters.mp hc).1
      have hr : 0 ≤ s.num := Rat.num_nonneg.mpr hi'.1
      have heq : (s.num:ℚ) = s := by simpa [h1'] using s.num_div_den
      have hu : s.num < 1 := by exact_mod_cast heq.trans_lt hi'.2
      exact hne (by rw [←heq,show s.num=0 by omega]; simp)
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd h1
    have hsize := (S.prime_sqrt p ((D.env.primes.mem hp).mpr (hp'.trans h))).trans
      (Nat.cast_le.mpr (Nat.le_of_dvd s.den_pos hp'))
    have hnorm := D.normal_pos I J
    apply (mul_le_mul_of_nonneg_left (D.raw_fourier hd hi hj hw s hsup)
      (show 0 ≤ 8 / D.normal I J by positivity)).trans
    rw [←mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hnorm.ne']
    exact ht _ hsize
  rw [complete_vanish h (D.raw_period hi hj r) hsup,norm_zero,mul_zero]
  positivity

end Setup
end
end Goldbach.Weights
