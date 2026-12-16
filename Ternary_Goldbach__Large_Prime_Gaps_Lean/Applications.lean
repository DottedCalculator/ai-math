import Verified
import Goldbach.Consequences
import Goldbach.Divisors

/-! # Corollaries of the checked pair theorem -/
namespace Goldbach

theorem abstract_count : AbstractCount := count_of_theorem1 theorem1_ii

/-- In particular there is a representation for every sufficiently large odd N.
The statement uses only the standard library and Mathlib vocabulary. -/
theorem consecutive_ternary_goldbach :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ g p q r : ℕ, 0 < g ∧ Even g ∧ N = (p+g)+q+r ∧ N = p+(q+g)+r ∧
        p.Prime ∧ (p+g).Prime ∧ q.Prime ∧ (q+g).Prime ∧ r.Prime ∧
        [p,p+g,q,q+g,r].Nodup ∧
        (∀ n : ℕ, p < n → n < p+g → ¬n.Prime) ∧
        (∀ n : ℕ, q < n → n < q+g → ¬n.Prime) ∧
        g ∣ p-1 ∧ g ∣ q^2-1 ∧ (g ∣ q-1 ↔ g.Coprime (N-2)) :=
  odd_of_theorem1 theorem1_ii

/-- A prescribed divisor, with the ratio bound from Corollary 29. -/
theorem prescribed_divisor : PrescribedDivisor :=
  divisors_from_rows (Fourier.reduce_weights smallModulusPNT
    (Weights.of_designs Weights.designs_exist)).rows

end Goldbach
