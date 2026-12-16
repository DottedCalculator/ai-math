import Goldbach.Weights.Product
import Goldbach.Weights.Perturbation

/-!
# The divisor polynomial and its complete second moment

The indexing set is a subset of the finite set of all allowed
(label, prime) flags. Distinct labels can share prime factors.
-/

namespace Goldbach.Weights
open Finset
noncomputable section

def v (p : ℕ) : ℝ := 1/((p:ℝ)-1)
def variance (i : Flag) := v i.2

lemma v_pos {p : ℕ} (hp : p.Prime) : 0 < v p :=
  one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast hp.one_lt))

lemma v_le_one {p : ℕ} (hp : p.Prime) : v p ≤ 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact one_div_le_one_div_of_le zero_lt_one (by linarith : 1 ≤ (p:ℝ)-1) |>.trans_eq (by norm_num)

lemma v_le {p : ℕ} (hp : p.Prime) : v p ≤ 2/(p:ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [v,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

def basis (r : Flag → ℕ) (A : Flags) (n : ℕ) :=
  ∏ i ∈ A, psi (v i.2) (r i) (n%i.2)

def amplitude (U : Flags) (r : Flag → ℕ) (c : Flags → ℝ) (n : ℕ) :=
  ∑ A ∈ U.powerset, c A * basis r A n

def squareWeight (U : Flags) (r : Flag → ℕ) (c : Flags → ℝ) (n : ℕ) :=
  amplitude U r c n ^ 2

def gram (w : Law) (r : Flag → ℕ) (χ : ℕ → ℕ → ℂ) : Kernel :=
  fun p => block (v p) r (w.region p) (χ p)

def charProduct (P : Finset ℕ) (χ : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∏ p ∈ P, χ p (n%p)

variable {U A B : Flags} {P : Finset ℕ} {r : Flag → ℕ} {c : Flags → ℝ}
  {w : Law} {χ : ℕ → ℕ → ℂ}

lemma basis_product (r : Flag → ℕ) (h : HasCols A P) (n : ℕ) :
    basis r A n = ∏ p ∈ P, mon (v p) r (col A p) (n%p) := by
  unfold basis
  rw [← prod_fiberwise_of_maps_to (g:=Prod.snd) h]
  apply prod_congr rfl
  intro p _
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

lemma basis_periodic (h : HasCols A P) (r : Flag → ℕ) {a b : ℕ}
    (he : a ≡ b [MOD period P]) : basis r A a = basis r A b := by
  apply prod_congr rfl
  intro i hi
  rw [show a%i.2=b%i.2 from he.of_dvd (dvd_per (h i hi))]

lemma square_periodic (h : HasCols U P) (r : Flag → ℕ) (c : Flags → ℝ)
    {a b : ℕ} (he : a ≡ b [MOD period P]) :
    squareWeight U r c a = squareWeight U r c b := by
  unfold squareWeight amplitude
  congr 1
  apply sum_congr rfl
  intro A hA
  rw [basis_periodic (fun i hi => h i (mem_powerset.mp hA hi)) r he]

lemma basis_le_one (hp : Primes P) (h : HasCols A P) (r : Flag → ℕ) (n : ℕ) :
    |basis r A n| ≤ 1 := by
  rw [basis,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i hi =>
    psi_abs (v_pos (hp _ (h i hi))).le (v_le_one (hp _ (h i hi))) _ _

lemma gram_term (hp : Primes P) (ha : HasCols A P) (hb : HasCols B P)
    (w : Law) (r : Flag → ℕ) (χ : ℕ → ℕ → ℂ) :
    w.mean (period P) (fun n => charProduct P χ n * (basis r A n:ℂ) * basis r B n) =
      term P (gram w r χ) A B := by
  have he : ∀ n, charProduct P χ n * (basis r A n:ℂ) * basis r B n =
      ∏ p ∈ P, χ p (n%p) * (mon (v p) r (col A p) (n%p):ℂ) * mon (v p) r (col B p) (n%p) := by
    intro n
    rw [basis_product r ha, basis_product r hb,charProduct,Complex.ofReal_prod,
      Complex.ofReal_prod,prod_mul_distrib,prod_mul_distrib]
  simp_rw [he]
  exact w.tensor hp (fun p t => χ p t * (mon (v p) r (col A p) t:ℂ) * mon (v p) r (col B p) t)

lemma moment (hp : Primes P) (h : HasCols U P)
    (w : Law) (r : Flag → ℕ) (c : Flags → ℝ) (χ : ℕ → ℕ → ℂ) :
    w.mean (period P) (fun n => charProduct P χ n * squareWeight U r c n) =
      form U P (gram w r χ) c c := by
  have he : ∀ n, charProduct P χ n * squareWeight U r c n =
      ∑ A ∈ U.powerset, ∑ B ∈ U.powerset, (c A:ℂ) * c B *
      (charProduct P χ n * (basis r A n:ℂ) * basis r B n) := by
    intro n
    simp only [squareWeight,amplitude,sq,Complex.ofReal_mul,Complex.ofReal_sum,
      sum_mul_sum]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [Law.sum_mean,form]
  apply sum_congr rfl
  intro A hA
  rw [Law.sum_mean]
  apply sum_congr rfl
  intro B hB
  have ha : HasCols A P := fun i hi => h i (mem_powerset.mp hA hi)
  have hb : HasCols B P := fun i hi => h i (mem_powerset.mp hB hi)
  rw [Law.const_mean,gram_term hp ha hb]

structure RegularRoots (P : Finset ℕ) (U : Flags) (r : Flag → ℕ) (w : Law) : Prop where
  primes : Primes P
  cols : HasCols U P
  roots : ∀ p ∈ P, ∀ i ∈ col U p, r i ∈ w.region p
  separate : ∀ p ∈ P, Set.InjOn r (col U p)
  sparse : ∀ p ∈ P, ((col U p).card:ℝ) * (4 * v p) ≤ 1

namespace RegularRoots
variable (H : RegularRoots P U r w)
include H

lemma variance_pos (a : Flag) (ha : a ∈ U) : 0 < variance a := v_pos (H.primes _ (H.cols _ ha))

lemma column {p : ℕ} (hp : p ∈ P) : Column (col U p) (v p) r (w.region p) := by
  have hpr := H.primes _ hp
  refine ⟨card_pos.mp (w.prime_card_pos hpr),v_pos hpr,v_le_one hpr,?_,H.roots p hp,H.separate p hp⟩
  have h0 : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hpr.one_lt)
  rcases w.region_prime_card hpr with h|h
  · left; rw [h,v]; field_simp; ring
  right
  rw [h,Nat.cast_sub hpr.one_le,Nat.cast_one,v,mul_one_div_cancel h0.ne']

lemma principal {p : ℕ} (hp : p ∈ P) :
    columnNorm U (errorKernel (gram w r (fun _ _ => 1)) variance ∅) p ≤
      20*((col U p).card + 2:ℝ)^3 * v p ^ 2 := by
  have hv : ∀ i ∈ col U p, variance i = v p := fun i hi => congrArg v (mem_slice.mp hi).2
  simpa only [errorKernel, notMem_empty, ↓reduceIte,gram,columnNorm] using
    (H.column hp).principal hv (H.sparse p hp)

lemma twisted {p : ℕ} (hp : p ∈ P) {χ : ℕ → ℕ → ℂ}
    (hχ : ∀ n ∈ w.region p, ‖χ p n‖ ≤ 1)
    (hsum : ‖∑ n ∈ w.region p, χ p n‖ ≤ 1) :
    columnNorm U (gram w r χ) p ≤ 9 * ((col U p).card + 2:ℝ)^2 * v p :=
  (H.column hp).twisted hχ hsum (H.sparse p hp)

end RegularRoots
end
end Goldbach.Weights
