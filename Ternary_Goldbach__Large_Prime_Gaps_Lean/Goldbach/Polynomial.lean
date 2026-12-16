import Goldbach.Cells

/-! # Finite expansions into congruence cells -/
namespace Goldbach
open Finset
noncomputable section

/-- A term need not have positive coefficient. Different indices may
give the same cell, which avoids collecting coefficients in estimates. -/
structure SievePoly where
  ι : Type
  I : Finset ι
  a : ι → ℝ
  cell : ι → Cell

namespace SievePoly

def eval (W : SievePoly) (t : ℕ) := ∑ i ∈ W.I, W.a i * (W.cell i).indicator t
def cost (W : SievePoly) := ∑ i ∈ W.I, |W.a i|

def Small (W : SievePoly) (Q : ℕ) (Z : ℝ) : Prop :=
  W.cost ≤ Z ∧ ∀ i ∈ W.I, ((Q * (W.cell i).m : ℕ):ℝ) ≤ Z

def main (W : SievePoly) (P : Line) := ∑ i ∈ W.I, W.a i * (W.cell i).primeDensity P
def mean (W : SievePoly) := ∑ i ∈ W.I, W.a i / (W.cell i).m

/-- Uniform error bound for weighted prime counts on an interval of indices. -/
theorem prime_transfer (W : SievePoly) {P : Line} {X Z : ℝ} {l h : ℕ}
    (hap : APAt X) (hw : W.Small P.Q Z)
    (hl : Z ≤ P.val l) (hu : Z ≤ X^(1/256:ℝ)) (hh : (P.val h:ℝ) ≤ X) (hle : l ≤ h) :
    |(∑ t ∈ Ioc l h, W.eval t * theta (P.val t)) - ((h:ℝ)-l) * W.main P| ≤
      W.cost * (2 * X^(127/128:ℝ)) := by
  unfold eval main cost
  simp only [sum_mul]
  conv_lhs => arg 1; lhs; rw [sum_comm]
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  have hs := hw.2 i hi
  have he := Line.prime_prefix (P:=P) (c:=W.cell i) hap (hs.trans hu)
    (Nat.cast_le.mp (hs.trans hl)) hh hle
  simp only [mul_assoc,←mul_sum]
  rw [mul_left_comm ((h:ℝ)-l),←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

end SievePoly
end
end Goldbach
