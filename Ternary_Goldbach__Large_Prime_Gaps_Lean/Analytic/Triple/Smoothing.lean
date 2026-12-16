import Analytic.Triple.Rotation

/-! # Averaging over differences of a set of shifts -/
namespace Goldbach.Triple
open Finset Real ComplexConjugate _root_.Goldbach.Fourier
noncomputable section

def smooth (m : ℕ) (B : Finset ℕ) (f : Signal) : Signal :=
  fun x => (∑ a ∈ B, ∑ b ∈ B, f (turn m a b x)) / (B.card:ℝ)^2

def phasor (m : ℕ) (B : Finset ℕ) (i : ℕ) :=
  ∑ a ∈ B, wave ((i:ℝ)/m) a

def damp (m : ℕ) (B : Finset ℕ) (i : ℕ) :=
  ‖phasor m B i‖^2 / (B.card:ℝ)^2

variable {m v i x : ℕ} {B : Finset ℕ} {f g : Signal} {δ : ℝ}

lemma smooth_nn (hm : 0 < m) (B : Finset ℕ) (h : ∀ i ∈ range m, 0 ≤ f i) (x : ℕ) :
    0 ≤ smooth m B f x :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    h _ (mem_range.mpr (turn_lt hm ..))) (sq_nonneg _)

lemma smooth_mono (hB : B ⊆ Icc 1 v) (hx : x ∈ Icc (2*v) (6*v))
    (h : ∀ i ∈ Ioc 0 (8*v), f i ≤ g i) :
    smooth (32*v) B f x ≤ smooth (32*v) B g x :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun _ ha => sum_le_sum fun _ hb => h _ (turn_inside (hB ha) (hB hb) hx))
    (sq_nonneg _)

lemma smooth_add (m : ℕ) (B : Finset ℕ) (f g : Signal) (x : ℕ) :
    smooth m B (fun n => f n + g n) x = smooth m B f x + smooth m B g x := by
  simp only [smooth,sum_add_distrib,add_div]

lemma smooth_mul (m : ℕ) (B : Finset ℕ) (f : Signal) (c : ℝ) (x : ℕ) :
    smooth m B (fun n => f n * c) x = smooth m B f x * c := by
  simp only [smooth,←sum_mul,div_mul_eq_mul_div]

lemma smooth_sum {ι : Type*} (m : ℕ) (B : Finset ℕ) (T : Finset ι) (f : ι → Signal) (x : ℕ) :
    smooth m B (fun n => ∑ j ∈ T, f j n) x = ∑ j ∈ T, smooth m B (f j) x := by
  unfold smooth
  rw [←sum_div]
  simp_rw [sum_comm (s:=B) (t:=T)]

lemma smooth_const (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hx : x ∈ Icc (2*v) (6*v))
    {c : ℝ} (h : ∀ i ∈ Ioc 0 (8*v), f i = c) :
    smooth (32*v) B f x = c := by
  have he : (∑ a ∈ B, ∑ b ∈ B, f (turn (32*v) a b x)) = ∑ _a ∈ B, ∑ _b ∈ B, c :=
    sum_congr rfl fun _ ha => sum_congr rfl fun _ hb => h _ (turn_inside (hB ha) (hB hb) hx)
  rw [smooth,he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  field_simp

lemma phasor_bound (m i : ℕ) (B : Finset ℕ) : ‖phasor m B i‖ ≤ B.card := by
  calc
    _ ≤ ∑ _ ∈ B, (1:ℝ) := norm_sum_le_of_le _ fun _ _ => by rw [wave,norm_e]
    _ = _ := by simp

lemma damp_nn (m i : ℕ) (B : Finset ℕ) : 0 ≤ damp m B i :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma damp_le (m i : ℕ) (B : Finset ℕ) : damp m B i ≤ 1 := by
  rcases (Nat.cast_nonneg (α:=ℝ) B.card).eq_or_lt with h|h
  · simp [damp,←h]
  exact (div_le_one (sq_pos_of_pos h)).mpr
    (pow_le_pow_left₀ (norm_nonneg _) (phasor_bound m i B) 2)

lemma damp_total (hm : 0 < m) (hs : B ⊆ range m) (hb : 0 < B.card) :
    (∑ i ∈ range m, damp m B i) = m/(B.card:ℝ) := by
  let f : Signal := fun n => if n ∈ B then 1 else 0
  have hh (i : ℕ) : hat m f i = phasor m B i := by
    simp only [hat,ft,f,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
      ite_mul,one_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hs,phasor]
  have h := parseval hm (f:=f) (fun _ _ => by dsimp only [f]; split <;> norm_num)
  have he : (∑ x ∈ range m, f x^2) = (B.card:ℝ) := by
    simp [f,ite_pow,sum_ite_mem,inter_eq_right.mpr hs]
  simp_rw [hh,he] at h
  unfold damp
  rw [←sum_div,h]
  field_simp

lemma smooth_hat (hs : B ⊆ range m) (f : Signal) (i : ℕ) :
    hat m (smooth m B f) i = hat m f i * (damp m B i:ℂ) := by
  let G := fun a b x => (f (turn m a b x):ℂ) * wave ((i:ℝ)/m) x
  have he : hat m (smooth m B f) i =
      (∑ a ∈ B, ∑ b ∈ B, ∑ x ∈ range m, G a b x) / ((B.card:ℂ)^2) := by
    simp only [hat,ft,smooth,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
      Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul,←sum_div,G]
    simp_rw [sum_comm (s:=range m) (t:=B)]
  have hh : ∀ a ∈ B, ∀ b ∈ B, (∑ x ∈ range m, G a b x) =
      hat m f i * (wave ((i:ℝ)/m) a * conj (wave ((i:ℝ)/m) b)) :=
    fun _ ha _ hb => turn_hat (mem_range.mp (hs ha)) (mem_range.mp (hs hb)) f i
  rw [he,sum_congr rfl (fun a ha => sum_congr rfl (hh a ha)),damp,Complex.ofReal_div,
      Complex.sq_norm,←Complex.mul_conj,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp only [phasor,map_sum,←sum_mul,←mul_sum,mul_div_assoc']

lemma smooth_error (hm : 0 < m) (hs : B ⊆ range m) (hb : 0 < B.card) (hx : x < m)
    (h : ∀ i ∈ range m, ‖hat m f i - hat m g i‖ ≤ δ) :
    |(m:ℝ)*smooth m B f x - m*smooth m B g x| ≤ δ * (m/B.card) := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_natCast,←inversion hm _ hx,←inversion hm _ hx,
    ←sum_sub_distrib,←damp_total hm hs hb,mul_sum]
  apply norm_sum_le_of_le
  intro i hi
  rw [smooth_hat hs,smooth_hat hs,←sub_mul,←sub_mul,norm_mul,norm_mul,
    Complex.norm_conj,wave,norm_e,mul_one,Complex.norm_of_nonneg (damp_nn ..)]
  exact mul_le_mul_of_nonneg_right (h i hi) (damp_nn ..)

end
end Goldbach.Triple
