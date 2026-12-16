import Goldbach.Statement

/-! # Required form of the prime estimate for congruence sums -/
namespace Goldbach
open Filter Finset
noncomputable section

def weightedPrimes (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => n % q = a % q),
    if Nat.Prime n then Real.log n else 0

/-- A deliberately weaker power-saving version of (4.1) for small moduli.
Uniformity includes endpoints much smaller than the ambient X. -/
def SmallModulusPNT : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ (q a : ℕ), 0 < q → (q:ℝ) ≤ X^(1/256:ℝ) → a.Coprime q →
    ∀ x : ℝ, 1 ≤ x → x ≤ X →
    |weightedPrimes q a x - x / q.totient| ≤ X^(127/128:ℝ)

end
end Goldbach
