import Goldbach.Weights.Lift

/-! # Finite interval error by counting complete periods -/

namespace Goldbach.Weights
open Finset
noncomputable section

lemma mean_norm (w : Law) (m : ℕ) (f : ℕ → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖w.mean m f‖ ≤ 1 := by
  rw [Law.mean,norm_div,Complex.norm_natCast]
  apply div_le_of_le_mul₀ (by positivity) zero_le_one
  rw [one_mul]
  exact (norm_sum_le_of_le (s:=w.region m) (n:=fun _ => 1) (fun i _ => h i)).trans_eq (by simp)

lemma ordinary_period {m : ℕ} (hm : 0 < m) {f : ℕ → ℂ}
    (hf : ∀ i j, i ≡ j [MOD m] → f i = f j) (a : ℕ) :
    ∑ i ∈ range (m*a), f i = ((m*a:ℕ):ℂ) * Law.ordinary.mean m f := by
  rw [blocks,Law.mean,Law.ordinary_region,card_range]
  have he (i j : ℕ) : f (i+m*j) = f i :=
    hf _ _ (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
  simp_rw [he,sum_const,card_range,nsmul_eq_mul]
  rw [←mul_sum,Nat.cast_mul]
  have hne : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

lemma ordinary_prefix {m : ℕ} (hm : 0 < m) {f : ℕ → ℂ}
    (hf : ∀ i j, i ≡ j [MOD m] → f i = f j) (h : ∀ i, ‖f i‖ ≤ 1) (a : ℕ) :
    ‖∑ i ∈ range a, f i - (a:ℂ) * Law.ordinary.mean m f‖ ≤ 2*m := by
  let b := m * (a/m)
  have hb : b ≤ a := Nat.mul_div_le _ _
  have hl : (a:ℝ) ≤ b + (m:ℝ) := by
    have he : b + a%m = a := Nat.div_add_mod a m
    have hh := Nat.mod_lt a hm
    exact_mod_cast (show a ≤ b + m by omega)
  have hu : ‖∑ i ∈ Ico b a, f i‖ ≤ (m:ℝ) := by
    apply (norm_sum_le_of_le (s:=Ico b a) (n:=fun _ => 1) (fun i _ => h i)).trans
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_sub hb]
    linarith
  let c := Law.ordinary.mean m f
  have h₂ : ‖((a:ℂ)-b)*c‖ ≤ (m:ℝ) := by
    rw [norm_mul,←Nat.cast_sub hb,Complex.norm_natCast]
    apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (mean_norm .ordinary m f h)).trans
    rw [Nat.cast_sub hb]; linarith
  rw [←sum_range_add_sum_Ico f hb,ordinary_period hm hf]
  change ‖(b:ℂ)*c + _ - (a:ℂ)*c‖ ≤ _
  rw [show (b:ℂ)*c + (∑ i ∈ Ico b a, f i) - (a:ℂ)*c =
    (∑ i ∈ Ico b a, f i) - ((a:ℂ)-b)*c by ring]
  apply (norm_sub_le ..).trans; linarith

theorem ordinary_interval {m : ℕ} (hm : 0 < m) {f : ℕ → ℂ}
    (hf : ∀ i j, i ≡ j [MOD m] → f i = f j) (h : ∀ i, ‖f i‖ ≤ 1)
    {l u : ℕ} (hl : l ≤ u) :
    ‖∑ i ∈ Ioc l u, f i - ((u:ℂ)-l) * Law.ordinary.mean m f‖ ≤ 4*m := by
  have he : Ioc l u = Ico (l+1) (u+1) := by ext; simp
  rw [he,sum_Ico_eq_sub f (by omega)]
  let c := Law.ordinary.mean m f
  have e : (∑ i ∈ range (u+1), f i) - (∑ i ∈ range (l+1), f i) - ((u:ℂ)-l)*c =
      ((∑ i ∈ range (u+1), f i) - (↑(u+1:ℕ):ℂ)*c) -
      ((∑ i ∈ range (l+1), f i) - (↑(l+1:ℕ):ℂ)*c) := by push_cast; ring
  rw [e]
  exact (norm_sub_le ..).trans ((add_le_add (ordinary_prefix hm hf h _) (ordinary_prefix hm hf h _)).trans_eq
    (by ring))

end
end Goldbach.Weights
