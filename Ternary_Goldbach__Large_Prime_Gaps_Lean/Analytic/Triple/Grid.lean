import Analytic.Residual

/-! # Fourier transforms of finite measures on a common grid -/
namespace Goldbach.Triple
open Finset Real ComplexConjugate _root_.Goldbach.Fourier
noncomputable section

abbrev Signal := ℕ → ℝ

def ft (m : ℕ) (f : Signal) (α : ℝ) : ℂ :=
  ∑ x ∈ range m, (f x:ℂ)*wave α x

def hat (m : ℕ) (f : Signal) (a : ℕ) := ft m f ((a:ℝ)/m)
def joinFreq (m a b : ℕ) := ((a:ℝ)-b)/m

structure Bounded (m : ℕ) (f : Signal) : Prop where
  nn : ∀ x ∈ range m, 0 ≤ f x
  total : ∑ x ∈ range m, f x ≤ 3

variable {m : ℕ} {f μ : Signal}

lemma Bounded.mono (h : Bounded m μ) (hf : ∀ n ∈ range m, 0 ≤ f n ∧ f n ≤ μ n) :
    Bounded m f :=
  ⟨fun _ h => (hf _ h).1,(sum_le_sum fun _ h => (hf _ h).2).trans h.total⟩

lemma Bounded.norm (h : Bounded m f) (α : ℝ) : ‖ft m f α‖ ≤ 3 := by
  apply le_trans _ h.total
  apply norm_sum_le_of_le
  intro x hx
  rw [norm_mul,wave,norm_e,mul_one,Complex.norm_of_nonneg (h.nn x hx)]

lemma parseval (hm : 0 < m) (hf : ∀ n ∈ range m, 0 ≤ f n) :
    (∑ a ∈ range m, ‖hat m f a‖^2) = (m:ℝ) * ∑ n ∈ range m, f n ^ 2 := by
  let μ : Mass := ⟨range m,f,hf⟩
  exact grid_parseval hm μ (fun _ h => mem_range.mp h)

lemma Bounded.energy (h : Bounded m f) (hm : 0 < m) {V : ℝ}
    (hv : 0 ≤ V) (hcap : ∀ n ∈ range m, f n ≤ V/m) :
    (∑ a ∈ range m, ‖hat m f a‖^2) ≤ 3*V := by
  rw [parseval hm h.nn]
  calc
    _ ≤ (m:ℝ) * ∑ n ∈ range m, f n * (V/m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro n hn
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hcap _ hn) (h.nn n hn)
    _ ≤ (m:ℝ) * (3 * (V/m)) := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.total (by positivity))
        (by positivity)
    _ = _ := by field_simp

lemma Bounded.weighted (h : Bounded m f) {g : ℕ → ℂ} :
    ‖∑ x ∈ range m, (f x:ℂ)*g x‖^2 ≤ 3 * ∑ x ∈ range m, f x * ‖g x‖^2 := by
  have he : ‖∑ x ∈ range m, (f x:ℂ)*g x‖ ≤ ∑ x ∈ range m, f x * ‖g x‖ :=
    norm_sum_le_of_le _ (fun x hx => by rw [norm_mul,Complex.norm_of_nonneg (h.nn _ hx)])
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  have hn : ∀ x ∈ range m, 0 ≤ f x * ‖g x‖^2 :=
    fun x hx => mul_nonneg (h.nn x hx) (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right h.total (sum_nonneg hn))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ h.nn hn (fun _ _ => le_of_eq (by ring))

def phaseAdjust (z : ℂ) : ℂ := conj z / (‖z‖:ℂ)

lemma adjust (z : ℂ) : z * phaseAdjust z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  rw [phaseAdjust,←mul_div_assoc,Complex.mul_conj,←Complex.sq_norm]
  push_cast; field_simp

lemma adjust_bound (z : ℂ) : ‖phaseAdjust z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h,phaseAdjust]
  rw [phaseAdjust,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

def synthesis (m : ℕ) (T : Finset ℕ) (v : ℕ → ℂ) (x : ℕ) :=
  ∑ i ∈ T, wave ((i:ℝ)/m) x * v i

lemma synthesis_adjust (m : ℕ) (T : Finset ℕ) (f : Signal) :
    (∑ i ∈ T, ‖hat m f i‖) =
      ‖∑ x ∈ range m, (f x:ℂ)*synthesis m T (fun i => phaseAdjust (hat m f i)) x‖ := by
  have he : ∀ i, (‖hat m f i‖:ℂ) =
      ∑ x ∈ range m, (f x:ℂ) * (wave ((i:ℝ)/m) x * phaseAdjust (hat m f i)) := by
    intro i
    simp_rw [←mul_assoc,←sum_mul]
    exact (adjust _).symm
  conv_lhs => rw [←Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm]
  simp only [synthesis,mul_sum]

lemma synthesis_bound (m : ℕ) (T : Finset ℕ) (μ : Signal) (v : ℕ → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    (∑ x ∈ range m, μ x * ‖synthesis m T v x‖^2) ≤
      ∑ i ∈ T, ∑ j ∈ T, ‖ft m μ (joinFreq m i j)‖ := by
  have he (x : ℕ) :
      (↑(μ x * ‖synthesis m T v x‖^2):ℂ) =
      ∑ i ∈ T, ∑ j ∈ T, (μ x:ℂ) * wave (joinFreq m i j) x * (v i * conj (v j)) := by
    rw [Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj]
    simp only [synthesis,map_sum,map_mul,sum_mul_sum]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [joinFreq,wave,wave,wave,sub_div,sub_mul,e_sub]
    ring
  rw [←Complex.ofReal_re (∑ x ∈ range m, μ x * ‖synthesis m T v x‖^2),Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm,Complex.re_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm,Complex.re_sum]
  apply sum_le_sum
  intro j _
  rw [←sum_mul]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _) (hv _)).trans (hv _))

theorem gram_bound (h : Bounded m μ) (hdom : ∀ x ∈ range m, 0 ≤ f x ∧ f x ≤ μ x)
    {δ : ℝ} (hd : 0 ≤ δ) (T : Finset ℕ) (ht : ∀ i ∈ T, δ ≤ ‖hat m f i‖) :
    ((T.card:ℝ)*δ)^2 ≤ 3 * ∑ i ∈ T, ∑ j ∈ T, ‖ft m μ (joinFreq m i j)‖ := by
  let v := fun i => phaseAdjust (hat m f i)
  have hh : (T.card:ℝ)*δ ≤ ∑ i ∈ T, ‖hat m f i‖ := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum ht
  rw [synthesis_adjust] at hh
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  apply ((h.mono hdom).weighted).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (synthesis_bound m T μ v (fun i => adjust_bound _))
  exact sum_le_sum fun _ hx => mul_le_mul_of_nonneg_right (hdom _ hx).2 (sq_nonneg _)

end
end Goldbach.Triple
