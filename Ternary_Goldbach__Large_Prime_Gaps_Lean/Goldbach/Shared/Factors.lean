import Goldbach.Shared.Left

/-!
# Allocation of the Fourier coefficients to the two rows

ρ bounds local coefficients of the row measures. The second row uses
weights α for Bessel's inequality. The first row pays the remaining
factor β, including one extra x at each large prime. On the diagonal
the two costs multiply to at least ρ.
-/
namespace Goldbach.Shared
open Finset Weights Real
noncomputable section

def strength (k : ℕ) := 18 * ((k:ℝ)+2)^2
def root20 (p : ℕ) := (p:ℝ)^((20:ℝ)⁻¹)

def decay (B : SetP) (k : ℕ) (p : ℕ) :=
  if p ∈ B then (p:ℝ)^(-(4/5:ℝ)) else strength k / p

def rightFactor (B : SetP) (k : ℕ) (p : ℕ) :=
  if p ∈ B then 1/(root20 p)^5 else 1/(4 * strength k)

def leftFactor (B : SetP) (k : ℕ) (x : ℝ) (p : ℕ) :=
  (if p ∈ B then x else 1) * decay B k p / rightFactor B k p

def fixedCost (k : ℕ) := (4 * strength k ^ 2)^2

variable {k p : ℕ} {P B : SetP} {x : ℝ}

lemma strength_ge (k : ℕ) : 1 ≤ strength k := by unfold strength; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
lemma strength_pos (k : ℕ) : 0 < strength k := zero_lt_one.trans_le (strength_ge _)
lemma fixedCost_pos (k : ℕ) : 0 < fixedCost k := by
  have := strength_pos k
  unfold fixedCost; positivity

lemma right_pos (hp : p.Prime) (B : SetP) (k : ℕ) : 0 < rightFactor B k p := by
  have := strength_pos k
  have := hp.pos
  unfold rightFactor root20; split <;> positivity

lemma decay_pos (hp : p.Prime) (B : SetP) (k : ℕ) : 0 < decay B k p := by
  have := strength_pos k
  have := hp.pos
  unfold decay; split <;> positivity

lemma left_pos (hp : p.Prime) (B : SetP) (k : ℕ) (hx : 0 < x) : 0 < leftFactor B k x p := by
  have := right_pos hp B k
  have := decay_pos hp B k
  unfold leftFactor; split <;> positivity

lemma right_left (hp : p.Prime) (B : SetP) (k : ℕ) (x : ℝ) :
    rightFactor B k p * leftFactor B k x p =
      (if p ∈ B then x else 1) * decay B k p := by
  have := right_pos hp B k
  rw [leftFactor,mul_div_cancel₀ _ this.ne']

lemma decode_factor {T : SetP} (hp : Primes T) (B : SetP) (k : ℕ) (x : ℝ) :
    mult (rightFactor B k) T * mult (leftFactor B k x) T =
      x ^ (T ∩ B).card * mult (decay B k) T := by
  rw [mult,mult,←prod_mul_distrib]
  have he : ∀ p ∈ T, rightFactor B k p * leftFactor B k x p =
      (if p ∈ B then x else 1) * decay B k p := fun _ h => right_left (hp _ h) B k x
  rw [prod_congr rfl he,prod_mul_distrib,prod_ite_mem,prod_const]
  rfl

lemma decay_lower (hp : p.Prime) (B : SetP) (k : ℕ) : 1/(p:ℝ) ≤ decay B k p := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  unfold decay
  split
  · simpa [Real.rpow_neg (show (0:ℝ) ≤ p by positivity)] using
      rpow_le_rpow_of_exponent_le hp1 (show -(1:ℝ) ≤ -(4/5:ℝ) by norm_num)
  exact div_le_div_of_nonneg_right (strength_ge _) (by positivity)

lemma ready (h : LocalScale P B k x) {U : Flags} (hf : Fits P B k x U)
    (hm : p ∈ P) :
    9 * ((col U p).card+2:ℝ)^2 * v p ≤ decay B k p := by
  unfold decay
  split
  · exact h.fourier hf _ hm
  next hB =>
    have hk := hf.card _ hm
    simp [slots,hB] at hk
    have he := v_le (h.primes _ hm)
    apply le_trans (b:=9 * ((k:ℝ)+2)^2 * (2 / p))
    · have := (v_pos (h.primes _ hm))
      gcongr
    unfold strength
    exact le_of_eq (by ring)

lemma low_factors (hp : p.Prime) (hm : p ∉ B) (k : ℕ) (x : ℝ) :
    let a := rightFactor B k p
    let r := decay B k p
    (a^2*p*r + a^2 + p*a*r ≤ 1) ∧ a*r ≤ 1/p ∧
      penalty (leftFactor B k x) p = fixedCost k * (1/p) := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hK := strength_ge k
  have hK' := strength_pos k
  simp only [penalty,leftFactor,rightFactor,decay,ite_eq_right hm,one_mul,fixedCost]
  refine ⟨?_,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    norm_num
  field_simp

lemma root20_props (hx : 4 ≤ x) (hm : x^40 ≤ (p:ℝ)) :
    x^2 ≤ root20 p ∧ root20 p ^ 20 = p ∧ (p:ℝ)^(-(4/5:ℝ)) = 1/root20 p ^ 16 := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hm
  unfold root20
  refine ⟨?_,?_,?_⟩
  · rw [le_rpow_inv_iff_of_pos (by positivity) hp.le (by norm_num),
      show (20:ℝ) = ↑(20:ℕ) by norm_num,Real.rpow_natCast,←pow_mul]
    exact hm
  · rw [←Real.rpow_mul_natCast hp.le]
    norm_num
  rw [←Real.rpow_mul_natCast hp.le,Real.rpow_neg hp.le]
  norm_num

lemma high_factors (hp : p.Prime) (hB : p ∈ B) (k : ℕ) (hx : 4 ≤ x) (hm : x^40 ≤ (p:ℝ)) :
    let a := rightFactor B k p
    let r := decay B k p
    (a^2*p*r + a^2 + p*a*r ≤ 1) ∧ a*r ≤ 1/x^2 * (1/p) ∧
      penalty (leftFactor B k x) p ≤ 1/x^2 := by
  have hx0 : 0 < x := by linarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  obtain ⟨h₁,h₂,h₃⟩ := root20_props hx hm
  have ht : 3 ≤ root20 p := by nlinarith
  have ht1 : 1 ≤ root20 p := by linarith
  have ht0 : 0 < root20 p := by linarith
  simp only [penalty,leftFactor,rightFactor,decay,ite_eq_left hB,h₃]
  refine ⟨?_,?_,?_⟩
  · rw [←h₂]
    have h₄ : root20 p ^ 4 ≤ root20 p ^ 9 := pow_le_pow_right₀ ht1 (by decide)
    have h₅ : 1 ≤ root20 p ^ 9 := one_le_pow₀ ht1
    have h₆ := mul_le_mul_of_nonneg_left ht (show 0 ≤ root20 p ^ 9 by positivity)
    field_simp
    nlinarith only [h₄,h₅,h₆]
  · rw [←h₂]
    field_simp
    exact h₁
  rw [←h₂]
  field_simp
  nlinarith [pow_le_pow_left₀ (sq_nonneg x) h₁ 2]

end
end Goldbach.Shared
