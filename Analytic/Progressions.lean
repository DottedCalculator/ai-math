import Analytic.Unsmooth
import Goldbach.Progressions

/-!
# Primes in progressions, with a power saving for small moduli

This is the transfer from the primitive Riesz estimate to the theta sum,
uniform in the residue class and in the endpoint. Losses here are chosen
to leave room for a large family of moduli in the sieve.
-/

namespace Goldbach.Analytic
open Filter OAI.LargePrimeGaps Finset
noncomputable section

lemma natlog_le {X x : ℝ} (hx : 1 ≤ x) (hu : x ≤ X) :
    (Nat.log 2 ⌊x⌋₊:ℝ) ≤ 2 * Real.log X := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hx1 : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hf : (⌊x⌋₊:ℝ) ≤ X := (Nat.floor_le hx'.le).trans hu
  have hh : (2:ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ X :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hx1.ne') hf
  have hle := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hle
  have hn := Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊x⌋₊)
  nlinarith [Real.log_two_gt_d9]

lemma primitive_mean_bound {X x C : ℝ} {q : ℕ}
    (hq : 0 < q) (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) (hC : 0 < C)
    (hp : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive →
      ‖primeCharacterError x χ‖ ≤ C * Real.sqrt ((m:ℝ)+2) * inc X * Real.log X) :
    (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ.primitiveCharacter‖) / (q.totient:ℝ)
      ≤ C * (3*(q:ℝ)) * inc X * Real.log X := by
  let : NeZero q := ⟨hq.ne'⟩
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hn := inc_ge hX
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hφ,mul_comm _ (q.totient:ℝ)]
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, C * (3*(q:ℝ)) * inc X * Real.log X := by
      apply sum_le_sum
      intro χ _
      let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      have hle : (χ.conductor:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level
      have hs : Real.sqrt ((χ.conductor:ℝ)+2) ≤ 3*(q:ℝ) := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      have hi : 0 ≤ inc X := by linarith
      have hl : 0 ≤ Real.log X := by linarith
      exact (hp _ _ χ.primitiveCharacter_isPrimitive).trans (by gcongr)
    _ = _ := by rw [sum_const,card_univ,hcard,nsmul_eq_mul]

theorem theta_uniform (grh : DirichletGRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℝ), 2 ≤ X → 1 ≤ Real.log X → Real.log X ≤ inc X →
      ∀ q a : ℕ, 0 < q → (q:ℝ) ≤ X → a.Coprime q →
      ∀ x : ℝ, 1 ≤ x → x ≤ X →
        |weightedPrimes q a x - x / q.totient| ≤
          K * (q:ℝ) * inc X * Real.log X := by
  obtain ⟨C,hC,h⟩ := primitive_prefix grh
  refine ⟨3*C+4,by positivity,?_⟩
  intro X hX hL hl q a hq hqX ha x hx hux
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hX' : 1 ≤ X := by linarith
  have hL' : 0 ≤ Real.log X := by linarith
  have hi := inc_ge hX'
  have hi' : 0 ≤ inc X := by linarith
  have hqL := Real.log_le_log (zero_lt_one.trans_le hq') hqX
  have hd : (a%q).Coprime q := (Nat.mod_modEq a q).gcd_eq.trans ha
  have hθ := endpointClassError_le_character_sum x hq (Nat.mod_lt a hq) hd
  have hm := primitive_mean_bound (x:=x) hq hX' hL hC (fun m _ χ hχ => h m χ hχ X x hX hL hx hux)
  have hu := hθ.trans ((characterMeanError_le_primitive_average x hq).trans
    (add_le_add_left hm _))
  have hlow := Nat.floor_pos.mpr hx
  have hx0 : 0 ≤ x := by linarith
  have hux' := (Nat.floor_le hx0).trans hux
  have hf : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast hlow
  have herr := residueSlice_primepower_error hlow 0 q (a%q)
  have hroot : Real.sqrt ⌊x⌋₊ ≤ inc X := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow (by positivity) hux' (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (Real.rpow_le_rpow_of_exponent_le hX' (show (1:ℝ)/2 ≤ 63/64 by norm_num))
  have hterm : 2 * Real.sqrt ⌊x⌋₊ * Real.log ⌊x⌋₊ ≤ 2 * inc X * Real.log X := by
    have hs := Real.log_le_log (zero_lt_one.trans_le hf) hux'
    exact mul_le_mul (by gcongr) hs (Real.log_nonneg hf) (by positivity)
  have hcost : (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q ≤ 2 * inc X * Real.log X := by
    exact mul_le_mul ((natlog_le hx hux).trans (by gcongr)) hqL (Real.log_nonneg hq') (by positivity)
  have hall := (abs_sub_le (weightedPrimes q a x)
    (residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q (a%q)) (x/q.totient))
  rw [abs_sub_comm] at herr
  apply hall.trans
  refine (add_le_add (herr.trans hterm) hu).trans ?_
  linarith only [hcost,le_mul_of_one_le_left (mul_nonneg hi' hL') hq']

theorem small_modulus (grh : DirichletGRH) : SmallModulusPNT := by
  obtain ⟨K,hK,h⟩ := theta_uniform grh
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_atTop (show (0:ℝ)<1/256 by norm_num)).bound (one_div_pos.mpr hK),
    (isLittleO_log_rpow_atTop (show (0:ℝ)<63/64 by norm_num)).bound zero_lt_one]
    with X hX hL hl hi
  have hx : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx),
    abs_of_pos (by positivity),one_mul] at hi
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx),
    abs_of_pos (by positivity)] at hl
  have hl' : K * Real.log X ≤ X^(1/256:ℝ) := by
    rw [one_div,inv_mul_eq_div] at hl
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp hl
  intro q a hq hu ha t ht ht'
  have hxs : X^(1/256:ℝ) ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (1:ℝ)/256 ≤ 1 by norm_num)
  apply (h X hX hL hi q a hq (hu.trans hxs) ha t ht ht').trans
  have hlog : 0 ≤ Real.log X := by linarith
  calc
    _ = (K * Real.log X) * (q:ℝ) * X^(63/64:ℝ) := by unfold inc; ring
    _ ≤ X^(1/256:ℝ) * X^(1/256:ℝ) * X^(63/64:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx0,← Real.rpow_add hx0]; norm_num

end
end Goldbach.Analytic
