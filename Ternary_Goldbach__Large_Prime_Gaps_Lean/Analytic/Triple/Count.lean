import Analytic.Triple.Bohr

/-! # Transfer of an exact three-fold sum from the smoothed functions -/
namespace Goldbach.Triple
open Finset Real ComplexConjugate _root_.Goldbach.Fourier
noncomputable section

def count (m N : ℕ) (f g h : Signal) :=
  ∑ x ∈ range m, ∑ y ∈ range m, ∑ z ∈ range m,
    if x+y+z ≡ N [MOD m] then f x * g y * h z else 0

def summand (m N : ℕ) (f g h : Signal) (i : ℕ) :=
  hat m f i * hat m g i * hat m h i * conj (wave ((i:ℝ)/m) N)

variable {m N J t : ℕ} {B : Finset ℕ} {f g h : Signal} {C : ℝ}

lemma count_identity (hm : 0 < m) (N : ℕ) (f g h : Signal) :
    (↑((m:ℝ) * count m N f g h):ℂ) = ∑ i ∈ range m, summand m N f g h i := by
  have he (i x y z : ℕ) :
      (f x:ℂ)*wave ((i:ℝ)/m) x * (g y * wave ((i:ℝ)/m) y) *
        (h z * wave ((i:ℝ)/m) z) * conj (wave ((i:ℝ)/m) N) =
      (f x:ℂ)*g y*h z * e ((i:ℝ)/m * ((↑(x+y+z:ℕ):ℝ)-N)) := by
    rw [mul_sub,e_sub,←wave,←wave,wave_sum,wave_sum]
    ring
  have hex (i : ℕ) : summand m N f g h i =
      ∑ x ∈ range m, ∑ y ∈ range m, ∑ z ∈ range m,
      (f x:ℂ)*g y*h z * e ((i:ℝ)/m * ((↑(x+y+z:ℕ):ℝ)-N)) := by
    unfold summand hat ft
    rw [sum_mul_sum,sum_mul,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [sum_mul_sum,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [sum_mul]
    exact sum_congr rfl (fun z _ => he i x y z)
  simp_rw [hex]
  simp only [count,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    apply_ite Complex.ofReal,Complex.ofReal_zero,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←mul_sum,orthogonal hm]
  split <;> ring

def lossTerm (m : ℕ) (B : Finset ℕ) (f : Signal) (i : ℕ) :=
  (1 - damp m B i ^ 3) * ‖hat m f i‖^3

lemma one_minus_cube (m i : ℕ) (B : Finset ℕ) : 0 ≤ 1 - damp m B i ^ 3 :=
  sub_nonneg.mpr (pow_le_one₀ (damp_nn ..) (damp_le ..))

lemma lossTerm_nn (m i : ℕ) (B : Finset ℕ) (f : Signal) : 0 ≤ lossTerm m B f i :=
  mul_nonneg (one_minus_cube ..) (by positivity)

lemma product_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ x^3+y^3+z^3 := by
  let a := max (max x y) z
  have h₁ : x ≤ a := (le_max_left ..).trans (le_max_left ..)
  have h₂ : y ≤ a := (le_max_right ..).trans (le_max_left ..)
  have h₃ : z ≤ a := le_max_right ..
  have ha := hx.trans h₁
  calc
    _ ≤ a*a*a := by gcongr
    _ = a^3 := by ring
    _ ≤ _ := by
      have hp := pow_nonneg hx 3
      have hq := pow_nonneg hy 3
      have hr := pow_nonneg hz 3
      unfold a
      rcases max_choice (max x y) z with h|h <;> rw [h]
      · rcases max_choice x y with h'|h' <;> rw [h'] <;> linarith
      linarith

lemma summand_change (hs : B ⊆ range m) (N : ℕ) (f g h : Signal) (i : ℕ) :
    ‖summand m N f g h i -
      summand m N (smooth m B f) (smooth m B g) (smooth m B h) i‖ ≤
      lossTerm m B f i + lossTerm m B g i + lossTerm m B h i := by
  have he : summand m N f g h i - summand m N (smooth m B f) (smooth m B g) (smooth m B h) i =
      (↑(1-damp m B i^3:ℝ):ℂ) * summand m N f g h i := by
    simp only [summand,smooth_hat hs,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
    ring
  rw [he,norm_mul,Complex.norm_of_nonneg (one_minus_cube ..)]
  simp only [summand,norm_mul,Complex.norm_conj,wave,norm_e,mul_one,lossTerm,←mul_add]
  exact mul_le_mul_of_nonneg_left (product_cube (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
    (one_minus_cube ..)

lemma count_change (hm : 0 < m) (hs : B ⊆ range m) (N : ℕ) (f g h : Signal) :
    |m * count m N f g h -
      m * count m N (smooth m B f) (smooth m B g) (smooth m B h)| ≤
      (∑ i ∈ range m, lossTerm m B f i) + (∑ i ∈ range m, lossTerm m B g i) +
        ∑ i ∈ range m, lossTerm m B h i := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,
    count_identity hm,count_identity hm,←sum_sub_distrib,
    ←sum_add_distrib,←sum_add_distrib]
  exact norm_sum_le_of_le _ (fun i _ => summand_change hs N f g h i)

def tolerance (C : ℝ) (t J : ℕ) :=
  budget C*(t:ℝ)^83 * (48/J*27) + tailBound C/t

lemma loss_bound (hf : Restricted m t C f) (he : ∀ i ∈ spectrum m f t,
    1 - damp m B i ^ 3 ≤ 48/J) :
    (∑ i ∈ range m, lossTerm m B f i) ≤ tolerance C t J := by
  have hl : (∑ i ∈ spectrum m f t, lossTerm m B f i) ≤
      budget C*(t:ℝ)^83 * (48/J*27) := by
    apply le_trans (b:=∑ _ ∈ spectrum m f t, (48:ℝ)/J*27)
    · apply sum_le_sum
      intro i hi
      have hh : ‖hat m f i‖ ≤ 3 := hf.toBounded.norm _
      exact mul_le_mul (he i hi) (by
        exact (pow_le_pow_left₀ (norm_nonneg _) hh 3).trans_eq (by norm_num)) (by positivity) (by positivity)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hf.large (by positivity)
  rw [←sum_filter_add_sum_filter_not (range m) (fun i => level t < ‖hat m f i‖)]
  apply add_le_add hl
  simp only [not_lt]
  apply le_trans _ hf.small
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (pow_nonneg (damp_nn ..) _))

end
end Goldbach.Triple
