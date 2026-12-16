import Goldbach.Mass
import Mathlib.Analysis.Complex.Basic

/-!
# Weighted Bessel inequality from the absolute Gram matrix (§7)

No assumption of orthogonality is needed. Rational frequencies, with
the factor √b(d) already included, are the intended application.
-/

namespace Goldbach
open Finset ComplexConjugate
noncomputable section

variable {ι : Type*} {I : Finset ι} {C : ℝ}

lemma weighted_two_mul (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2*a*b ≤ (a^2/u)*v + (b^2/v)*u := by
  field_simp
  nlinarith [sq_nonneg (a*v-b*u)]

theorem schur {G : ι → ι → ℝ} (v w : ι → ℝ)
    (hs : ∀ i ∈ I, ∀ j ∈ I, G i j = G j i)
    (hg : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ G i j)
    (hw : ∀ i ∈ I, 0 < w i)
    (h : ∀ i ∈ I, ∑ j ∈ I, G i j * w j ≤ C * w i) :
    ∑ i ∈ I, ∑ j ∈ I, v i * v j * G i j ≤ C * ∑ i ∈ I, (v i)^2 := by
  let term := fun i j => (v i ^ 2 / w i) * (G i j * w j)
  have hup : ∑ i ∈ I, ∑ j ∈ I, term i j ≤ C * ∑ i ∈ I, v i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hwi := hw i hi
    unfold term
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (h i hi) (by positivity : 0 ≤ v i ^ 2 / w i)).trans_eq ?_
    field_simp
  have hsum : 2 * (∑ i ∈ I, ∑ j ∈ I, v i * v j * G i j) ≤
      (∑ i ∈ I, ∑ j ∈ I, term i j) + ∑ j ∈ I, ∑ i ∈ I, term j i := by
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j hj
    unfold term
    rw [← hs i hi j hj]
    linarith only [mul_le_mul_of_nonneg_right
      (weighted_two_mul (v i) (v j) (w i) (w j) (hw i hi) (hw j hj)) (hg i hi j hj)]
  linarith only [hsum,hup]

namespace Mass

def amp (μ : Mass) (f : ℕ → ℂ) : ℂ := ∑ n ∈ μ.carrier, (μ.w n : ℂ) * f n

def gram (μ : Mass) (φ : ι → ℕ → ℂ) (i j : ι) : ℝ :=
  ‖μ.amp fun n => φ i n * conj (φ j n)‖

def energy (μ : Mass) (I : Finset ι) (φ : ι → ℕ → ℂ) :=
  ∑ i ∈ I, ‖μ.amp (φ i)‖^2

lemma amp_re (μ : Mass) (f : ℕ → ℂ) :
    (μ.amp f).re = μ.avg (fun n => (f n).re) := by
  simp [amp, avg, Complex.re_sum]

lemma amp_sum (μ : Mass) (I : Finset ι) (f : ι → ℕ → ℂ) :
    μ.amp (fun n => ∑ i ∈ I, f i n) = ∑ i ∈ I, μ.amp (f i) := by
  simp only [amp,mul_sum]
  rw [sum_comm]

lemma amp_mul (μ : Mass) (f : ℕ → ℂ) (z : ℂ) :
    μ.amp (fun n => f n * z) = μ.amp f * z := by simp [amp,sum_mul,mul_assoc]

lemma amp_mul_left (μ : Mass) (z : ℂ) (f : ℕ → ℂ) :
    μ.amp (fun n => z * f n) = z * μ.amp f := by
  simp [amp,mul_sum,mul_left_comm]

lemma gram_symm (μ : Mass) (φ : ι → ℕ → ℂ) (i j : ι) :
    μ.gram φ i j = μ.gram φ j i := by
  unfold gram amp
  rw [← Complex.norm_conj]
  simp only [map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  simp only [mul_comm (φ j _)]

lemma avg_sq_le {μ : Mass} (hm : μ.total = 1) (f : ℕ → ℝ) :
    μ.avg f ^ 2 ≤ μ.avg (fun n => f n ^ 2) := by
  have h : μ.avg (fun n => f n * (2 * μ.avg f) - (μ.avg f)^2) ≤
      μ.avg (fun n => f n ^ 2) :=
    μ.avg_mono fun n _ => by nlinarith [sq_nonneg (f n - μ.avg f)]
  rw [avg_sub,avg_mul,avg_const,hm] at h
  linarith

lemma amp_sq_le {μ : Mass} (hm : μ.total = 1) (f : ℕ → ℂ) :
    ‖μ.amp f‖ ^ 2 ≤ μ.avg (fun n => ‖f n‖^2) := by
  have h : ‖μ.amp f‖ ≤ μ.avg (fun n => ‖f n‖) := by
    apply norm_sum_le_of_le
    intro i hi
    rw [norm_mul,Complex.norm_of_nonneg (μ.nonneg i hi)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (avg_sq_le hm _)

lemma synthesis_bound {μ : Mass} {φ : ι → ℕ → ℂ} (v : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 < w i)
    (h : ∀ i ∈ I, ∑ j ∈ I, μ.gram φ i j * w j ≤ C * w i) :
    μ.avg (fun n => ‖∑ i ∈ I, φ i n * v i‖^2) ≤ C * ∑ i ∈ I, ‖v i‖^2 := by
  let F := fun i j n => φ i n * conj (φ j n) * (v i * conj (v j))
  have he : ∀ n, ‖∑ i ∈ I, φ i n * v i‖^2 = (∑ i ∈ I, ∑ j ∈ I, F i j n).re := by
    intro n
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    simp only [map_sum,map_mul,sum_mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold F; ring
  simp_rw [he]
  rw [← amp_re, amp_sum]
  apply le_trans _ (schur (fun i => ‖v i‖) w (fun i _ j _ => μ.gram_symm φ i j)
    (fun _ _ _ _ => norm_nonneg _) hw h)
  rw [Complex.re_sum]
  apply sum_le_sum
  intro i hi
  rw [amp_sum,Complex.re_sum]
  apply sum_le_sum
  intro j hj
  refine (Complex.re_le_norm _).trans_eq ?_
  unfold F gram
  rw [amp_mul,norm_mul,norm_mul,Complex.norm_conj,mul_comm]

/-- μ is dominated by L times ν. -/
def Dominated (μ ν : Mass) (L : ℝ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → μ.avg f ≤ L * ν.avg f

theorem bessel {μ ν : Mass} {φ : ι → ℕ → ℂ} {L : ℝ}
    (hm : μ.total = 1) (hd : μ.Dominated ν L) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (w : ι → ℝ) (hw : ∀ i ∈ I, 0 < w i)
    (h : ∀ i ∈ I, ∑ j ∈ I, ν.gram φ i j * w j ≤ C * w i) :
    μ.energy I φ ≤ L * C := by
  let v := fun i => conj (μ.amp (φ i))
  let f := fun n => ∑ i ∈ I, φ i n * v i
  have he : μ.amp f = (μ.energy I φ : ℂ) := by
    unfold f energy v
    rw [amp_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i hi
    rw [amp_mul,Complex.mul_conj,Complex.sq_norm]
  have hsq := (amp_sq_le hm f).trans ((hd _ (fun _ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (synthesis_bound v w hw h) hL))
  rw [he, Complex.norm_real, Real.norm_eq_abs,sq_abs] at hsq
  have hsum : ∑ i ∈ I, ‖v i‖ ^ 2 = μ.energy I φ := by simp [energy,v]
  rw [hsum] at hsq
  by_contra! hbad
  have hp := lt_of_le_of_lt (mul_nonneg hL hC) hbad
  nlinarith only [hsq,mul_lt_mul_of_pos_right hbad hp]

end Mass
end
end Goldbach
