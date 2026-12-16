import Goldbach.Weights.Environment
import Analytic.Weights.Twist
import Goldbach.Weights.Leakage

/-! # Complete mean, leakage and Fourier bounds for the same family of polynomials -/

namespace Goldbach.Weights
open Finset _root_.Goldbach.Fourier
noncomputable section

lemma Primes.sqfree {P : Finset ℕ} (h : Primes P) : Squarefree (period P) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have h' := h.sub (subset_insert p P)
    have hpr := h _ (mem_insert_self p P)
    rw [period_insert hp,Nat.squarefree_mul_iff]
    exact ⟨h'.coprime hpr hp,hpr.squarefree,ih h'⟩

def Supported (w : Law) (P : Finset ℕ) (r : ℚ) : Prop :=
  ∀ n, w.accepts (period P) n → w.accepts r.den n

variable {P : Finset ℕ} {U : Flags} {r : Flag → ℕ} {w : Law} {f E : Flags → ℝ}

namespace RegularRoots
variable (h : RegularRoots P U r w)
include h

lemma approx (hf : Dominates U E f) (hE : Decreasing U E) :
    ‖w.mean (period P) (fun n => ↑(squareWeight U r f n)) - (energy U variance f:ℂ)‖ ≤
    (Real.exp (∑ p ∈ P, err U p) - 1) * energy U variance E := by
  have he := moment h.primes h.cols w r f (fun _ _ => 1)
  simp only [charProduct,prod_const_one,one_mul] at he
  rw [he]
  have hv : ∀ a ∈ U, 0 ≤ variance a := fun _ hi => (h.variance_pos _ hi).le
  exact (diagonal_error h.cols hv hf hE (fun _ hp => h.principal hp)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (prod_bound (P:=P)
      (b:=err U) (fun _ _ => err_nn ..)) _) (energy_nonneg hv _))

lemma leak {B : Finset ℕ} {F : Flags → ℝ} (hB : B ⊆ P)
    (hf : Dominates U E f) (hE : Decreasing U E)
    (hf' : Dominates U F f) (hF : DecreasesIn U F (P \ B)) :
    ‖w.mean (period P) (fun n => ↑(squareWeight U r f n))‖ ≤
      Real.exp (∑ p ∈ P, err U p) *
      (energy U variance F + (∑ p ∈ B, err U p) * energy U variance E) := by
  have he := moment h.primes h.cols w r f (fun _ _ => 1)
  simp only [charProduct,prod_const_one,one_mul] at he
  rw [he]
  have hv : ∀ a ∈ U, 0 ≤ variance a := fun _ hi => (h.variance_pos _ hi).le
  exact (split_envelope h.cols hv hf hE hf' hF hB (fun _ hp => h.principal hp)).trans
    (mul_le_mul_of_nonneg_right (prod_bound (fun _ _ => err_nn ..))
      (add_nonneg (energy_nonneg hv _) (mul_nonneg (sum_nonneg fun _ _ => err_nn ..)
        (energy_nonneg hv _))))

lemma fourier (hready : FourierReady P U)
    (hf : Dominates U E f) (hE : Decreasing U E) (s : ℚ) (hs : Supported w P s) :
    ‖complete w (period P) (squareWeight U r f) s‖ ≤
      (s.den:ℝ)^(-(4/5:ℝ)) * Real.exp (∑ p ∈ P, err U p) * energy U variance E := by
  have hv : ∀ a ∈ U, 0 ≤ variance a := fun _ hi => (h.variance_pos _ hi).le
  have hper : Periodic (squareWeight U r f) (period P) := fun _ _ => square_periodic h.cols r f
  by_cases hd : s.den ∣ period P
  · obtain ⟨χ,hχ⟩ := twist_exists h.primes hd
    have hp' : s.den.primeFactors ⊆ P :=
      fun i hi => (h.primes.mem (Nat.prime_of_mem_primeFactors hi)).mpr
        ((Nat.dvd_of_mem_primeFactors hi).trans hd)
    rw [complete_of_dvd h.primes.pos hper hd]
    simp_rw [hχ.product]
    rw [moment h.primes h.cols]
    let cost := fun p : ℕ => if p ∈ s.den.primeFactors then
      (p:ℝ)^(-(4/5:ℝ)) else err U p
    have hh : ∀ p ∈ P,
        columnNorm U (errorKernel (gram w r χ) variance s.den.primeFactors) p ≤ cost p := by
      intro p hp
      by_cases hb : p ∈ s.den.primeFactors
      · have htw := h.twisted (χ:=χ) hp (fun n _ => (hχ.unit p hp n).le)
          (hχ.local_sum h.primes w p hp (Nat.dvd_of_mem_primeFactors hb))
        simpa only [columnNorm,errorKernel,ite_eq_left hb,cost] using htw.trans (hready p hp)
      have hn : ¬p ∣ s.den := fun hdp => hb (Nat.mem_primeFactors.mpr
        ⟨h.primes _ hp,hdp,s.den_nz⟩)
      simpa only [columnNorm,errorKernel,ite_eq_right hb,notMem_empty,↓reduceIte,
        cost,gram,hχ.trivial p hp hn,err] using h.principal hp
    apply (form_bound h.cols hv hf hf hE hp' hh).trans
    have hfac : ∏ p ∈ s.den.primeFactors, cost p = (s.den:ℝ)^(-(4/5:ℝ)) := by
      have hx := Nat.prod_primeFactors_of_squarefree (h.primes.sqfree.squarefree_of_dvd hd)
      calc
        _ = ∏ p ∈ s.den.primeFactors, (p:ℝ)^(-(4/5:ℝ)) :=
          prod_congr rfl fun _ hp => ite_eq_left hp
        _ = _ := by
          rw [Real.finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (fun _ _ => Nat.cast_nonneg _) _, ← Nat.cast_prod,hx]
    rw [hfac]
    apply mul_le_mul_of_nonneg_right _ (energy_nonneg hv E)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hcost : ∏ p ∈ P \ s.den.primeFactors, (1 + cost p) =
        ∏ p ∈ P \ s.den.primeFactors, (1 + err U p) := prod_congr rfl fun p hp =>
      by simp only [cost,ite_eq_right (mem_sdiff.mp hp).2]
    rw [hcost]
    exact (prod_bound (fun _ _ => err_nn ..)).trans
      (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => err_nn ..)))
  rw [complete_vanish hd hper hs,norm_zero]
  exact mul_nonneg (by positivity) (energy_nonneg hv _)

end RegularRoots
end
end Goldbach.Weights
