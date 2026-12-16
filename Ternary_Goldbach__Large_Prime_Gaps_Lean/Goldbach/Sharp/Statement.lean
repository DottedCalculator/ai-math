import Goldbach.Triple.Statement
import Goldbach.Sharp.Scales

/-! # The quantitative lower bound of §1.1 for both three-pair assertions -/
namespace Goldbach.Sharp
open Filter Real
noncomputable section

/-- Here x = log X. -/
def cost (ν x : ℝ) := x / (log x)^ν * exp (-√(log (log x)))

def quantity (ν X : ℝ) := X * exp (-cost ν (log X))

def General : Prop :=
  ∀ ν : ℝ, 0 ≤ ν → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N : ℕ in atTop, Odd N →
      ∃ G : Finset ℕ, Triple.Lengths (H₀ N) c G ∧ ∀ g ∈ G,
        Triple.Triples N (c*H₀ N) (quantity ν N) N g (fun _ _ _ => True)

def Factorial : Prop :=
  ∀ ν : ℝ, 0 ≤ ν → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, let N := n.factorial+3;
      ∃ G : Finset ℕ, Triple.Lengths (H N) c G ∧ ∀ g ∈ G,
        g ∣ n.factorial ∧ Triple.Triples N (c*H N) (quantity ν N) N g (Triple.allOne g)

lemma cost_large {p : ℕ} {x ν : ℝ} (hp : ν+2 ≤ p) (hx : 0 < x) (hl : 400 ≤ log x)
    (hl' : 1 ≤ log (log x)) : 400 * step p x ≤ cost ν x := by
  have h₁ : 1 ≤ log x := by linarith
  have h₂ : 0 < log x := by linarith
  have he : 1/log x ≤ exp (-√(log (log x))) := by
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [←le_log_iff_exp_le h₂]
    exact sqrt_le_self_iff.mpr (Or.inr hl')
  have ht : (log x)^ν * (log x)^2 ≤ (log x)^p := by
    rw [←Real.rpow_two,←Real.rpow_add h₂]
    exact (rpow_le_rpow_of_exponent_le h₁ hp).trans_eq (rpow_natCast _ _)
  calc
    _ ≤ log x * step p x := mul_le_mul_of_nonneg_right hl (by unfold step; positivity)
    _ ≤ log x * (x / ((log x)^ν * (log x)^2)) := by
      unfold step
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx.le (by positivity) ht) h₂.le
    _ = x / (log x)^ν * (1/log x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma quantity_le {ν ε X : ℝ} (he : 0 < ε) (hX : 1 < X) (hl : 0 < log (log X)) :
    X * exp (-((1+ε)*cost ν (log X))) ≤ quantity ν X := by
  have hx := log_pos hX
  have h : 0 < cost ν (log X) := by unfold cost; positivity
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (le_mul_of_one_le_left h.le (by linarith)))) (by linarith)

end
end Goldbach.Sharp
