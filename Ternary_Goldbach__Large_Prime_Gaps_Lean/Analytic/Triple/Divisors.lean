import Goldbach.Rational
import OAI.NumberTheory.Ostmann.Arithmetic.DivisorGrowth

/-!
# Arithmetic estimate for pairs of nearby rational frequencies

Group a pair of denominators by its lcm. For fixed difference v the
lcm is a multiple of den(v), and the number of numerator choices is
at most five times the gcd. Only a very weak divisor bound is needed.
-/
namespace Goldbach.Triple
open Finset Real
noncomputable section

structure Arithmetic (C : ℝ) : Prop where
  big : 130 ≤ C
  tau : ∀ t L : ℕ, 0 < t → 0 < L → L ≤ t^128 →
    (L.divisors.card:ℝ)^2 ≤ C*t

lemma arithmetic_exists : ∃ C : ℝ, Arithmetic C := by
  obtain ⟨A,hA,ha⟩ := OAI.Ostmann.Arithmetic.divisors_card_pow_le_rpow 2 (1/128) (by norm_num)
  refine ⟨max 130 A,le_max_left _ _,?_⟩
  intro t L ht hl hle
  have hh : (L:ℝ)^(1/128:ℝ) ≤ t := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg L) (by exact_mod_cast hle :
      (L:ℝ) ≤ (t:ℝ)^128) (by norm_num : (0:ℝ) ≤ 1/128)).trans_eq
    rw [←Real.rpow_natCast_mul (by positivity)]
    norm_num
  exact (ha _ hl).trans (mul_le_mul (le_max_right _ _) hh (by positivity) (by positivity))

variable {t d e L : ℕ} {C : ℝ} {T : Finset ℕ} {f g : ℕ → ℚ} {v : ℚ}

lemma Arithmetic.pos (h : Arithmetic C) : 0 < C := by linarith [h.big]

lemma Arithmetic.harmonic (h : Arithmetic C) (ht : 0 < t) :
    (∑ i ∈ Icc 1 (t^128), 1/(i:ℝ)) ≤ C*t := by
  have hp : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have he := harmonic_le_one_add_log (t^128)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,Nat.cast_pow,log_pow] at he
  simp only [Rat.cast_inv,Rat.cast_natCast] at he
  simp only [one_div]
  apply he.trans
  push_cast
  nlinarith [log_le_self (by positivity : 0 ≤ (t:ℝ)),h.big]

lemma pair_card (hd : 0 < d) (hf : Set.InjOn f T)
    (h : ∀ k ∈ T, -2 ≤ f k ∧ f k ≤ 2 ∧ f k - g k = v ∧
      (f k).den = d ∧ (g k).den = e) : T.card ≤ 5 * Nat.gcd d e := by
  let b := Nat.gcd d e
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ hd
  have hq : 0 < (b:ℚ) := by exact_mod_cast hb
  rw [←card_range (5 * Nat.gcd d e)]
  apply card_le_card_of_injOn (fun k => ⌊(b:ℚ)*(f k+2)⌋₊)
  · intro k hk
    obtain ⟨hl,hu,_⟩ := h k hk
    apply mem_range.mpr
    rw [Nat.floor_lt (mul_nonneg hq.le (by linarith)),Nat.cast_mul,Nat.cast_ofNat]
    change _ < 5*(b:ℚ)
    nlinarith
  intro k hk j hj he
  obtain ⟨hl,_,hv,h₁,h₂⟩ := h _ hk
  obtain ⟨hl',_,hv',h₁',h₂'⟩ := h _ hj
  apply hf hk hj
  apply add_right_cancel (b:= (2:ℚ))
  apply Rational.frac_unique hb (by linarith) (by linarith) _ he
  rw [show (f k+2)-(f j+2) = f k-f j by ring]
  apply Nat.dvd_gcd (Rational.same_den h₁ h₁')
  rw [show f k-f j = g k-g j by linarith only [hv,hv']]
  exact Rational.same_den h₂ h₂'

lemma slice_cost (hd : 0 < d) (he : 0 < e) (hf : Set.InjOn f T)
    (h : ∀ k ∈ T, -2 ≤ f k ∧ f k ≤ 2 ∧ f k - g k = v ∧
      (f k).den = d ∧ (g k).den = e) :
    ∑ k ∈ T, 1/((f k).den:ℝ) * (1/(g k).den) ≤ 5/(Nat.lcm d e:ℝ) := by
  have hb := pair_card hd hf h
  have hL : 0 < (Nat.lcm d e:ℝ) := by exact_mod_cast Nat.lcm_pos hd he
  have hi : (Nat.gcd d e:ℝ) * (Nat.lcm d e:ℝ) = d*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  calc
    _ = ∑ _ ∈ T, 1/(d:ℝ) * (1/e) := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨_,_,_,h₁,h₂⟩ := h k hk
      rw [h₁,h₂]
    _ = (T.card:ℝ)/(d*e) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) hL,← hi]
      have hh : (T.card:ℝ) ≤ 5*Nat.gcd d e := by exact_mod_cast hb
      linarith only [mul_le_mul_of_nonneg_right hh hL.le]

def joined (f g : ℕ → ℚ) (k : ℕ) := Nat.lcm (f k).den (g k).den

lemma joined_pos (f g : ℕ → ℚ) (k : ℕ) : 0 < joined f g k :=
  Nat.lcm_pos (f k).den_pos (g k).den_pos

lemma lcm_block (hc : Arithmetic C) (ht : 0 < t) (hl : 0 < L) (hu : L ≤ t^128)
    (hf : Set.InjOn f T) (h : ∀ k ∈ T, -2 ≤ f k ∧ f k ≤ 2 ∧ f k - g k = v ∧ joined f g k = L) :
    (∑ k ∈ T, 1/((f k).den:ℝ) * (1/(g k).den)) ≤ C*t * (5/L) := by
  let a := fun k => ((f k).den,(g k).den)
  have hm : ∀ k ∈ T, a k ∈ L.divisors ×ˢ L.divisors := by
    intro k hk
    have he := (h k hk).2.2.2
    rw [←he]
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left ..,(joined_pos ..).ne'⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right ..,(joined_pos ..).ne'⟩⟩
  rw [←sum_fiberwise_of_maps_to hm]
  apply le_trans (b:=∑ _ ∈ L.divisors ×ˢ L.divisors, (5:ℝ)/L)
  · apply sum_le_sum
    rintro ⟨d,e⟩ hde
    let U := T.filter (fun k => a k = (d,e))
    by_cases hn : U.Nonempty
    case neg =>
      rw [show T.filter (fun k => a k = (d,e)) = ∅ from not_nonempty_iff_eq_empty.mp hn,sum_empty]
      positivity
    have hh : ∀ k ∈ U, -2 ≤ f k ∧ f k ≤ 2 ∧ f k - g k = v ∧
        (f k).den = d ∧ (g k).den = e := by
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      obtain ⟨h₁,h₂,h₃,_⟩ := h k hk
      exact ⟨h₁,h₂,h₃,Prod.mk.inj hk'⟩
    obtain ⟨k,hk⟩ := hn
    obtain ⟨_,_,_,hd,he⟩ := hh k hk
    have hL : Nat.lcm d e = L := by
      rw [←hd,←he]; exact (h k (mem_filter.mp hk).1).2.2.2
    rw [←hL]
    exact slice_cost (hd ▸ (f k).den_pos) (he ▸ (g k).den_pos)
      (hf.mono (filter_subset _ T)) hh
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,←sq]
  exact mul_le_mul_of_nonneg_right (hc.tau t L ht hl hu) (by positivity)

theorem difference_cost (hc : Arithmetic C) (ht : 0 < t) (hf : Set.InjOn f T)
    (h : ∀ k ∈ T, -2 ≤ f k ∧ f k ≤ 2 ∧ f k - g k = v ∧
      (f k).den ≤ t^64 ∧ (g k).den ≤ t^64) :
    (∑ k ∈ T, 1/((f k).den:ℝ) * (1/(g k).den)) ≤ 5*(C*t)^2 / v.den := by
  let j := fun k => joined f g k / v.den
  have hjoin (k : ℕ) (hk : k ∈ T) :
      v.den * j k = joined f g k ∧ joined f g k ≤ t^128 := by
    obtain ⟨_,_,hv,hd,he⟩ := h k hk
    have hv' : v.den ∣ joined f g k := hv ▸ Rat.sub_den_dvd_lcm _ _
    refine ⟨Nat.mul_div_cancel' hv',?_⟩
    apply (Nat.le_of_dvd (Nat.mul_pos (f k).den_pos (g k).den_pos)
      (Nat.lcm_dvd_mul ..)).trans
    exact (Nat.mul_le_mul hd he).trans_eq (pow_add t 64 64).symm
  let B := (Icc 1 (t^128)).filter (fun b => v.den * b ≤ t^128)
  have hm : ∀ k ∈ T, j k ∈ B := by
    intro k hk
    obtain ⟨he,hu⟩ := hjoin k hk
    have hp := joined_pos f g k
    have hp' : 0 < j k := Nat.pos_of_mul_pos_left (he.symm ▸ hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp',(Nat.div_le_self ..).trans hu⟩,he.trans_le hu⟩
  rw [←sum_fiberwise_of_maps_to hm]
  have hC := hc.pos
  have hv := v.den_pos
  calc
    _ ≤ ∑ b ∈ B, C*t * (5/((↑(v.den*b:ℕ)):ℝ)) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hl,hu⟩ := mem_filter.mp hb
      apply lcm_block (v:=v) hc ht (Nat.mul_pos hv (mem_Icc.mp hl).1) hu
        (hf.mono (filter_subset ..))
      intro k hk
      obtain ⟨hk,he⟩ := mem_filter.mp hk
      obtain ⟨h₁,h₂,h₃,_⟩ := h k hk
      exact ⟨h₁,h₂,h₃,by rw [←he]; exact (hjoin _ hk).1.symm⟩
    _ = (5*(C*t)/v.den) * ∑ b ∈ B, 1/(b:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Nat.cast_mul]; ring
    _ ≤ (5*(C*t)/v.den) * (C*t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)).trans
        (hc.harmonic ht)
    _ = _ := by ring

end
end Goldbach.Triple
