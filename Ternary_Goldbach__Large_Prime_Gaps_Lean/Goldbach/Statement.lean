import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Theorem 1 of *Consecutive primes in ternary Goldbach representations*

The parameter X is real. All primes, gaps and targets are natural numbers.
Both clauses use nested finite sets of choices, not just a lower bound on
the total number of triples. Only the second clause allows the family of
gaps to depend on N.
-/

open Filter
namespace Goldbach
noncomputable section

def H₀ (X : ℝ) : ℝ := Real.log X * Real.log (Real.log X)

def H (X : ℝ) : ℝ :=
  let x := Real.log X
  let L := Real.log x
  x * L ^ 2 * Real.log (Real.log L) / Real.log L ^ 2

def Target (X : ℝ) (N : ℕ) : Prop := Odd N ∧ X ≤ N ∧ (N : ℝ) ≤ 5 * X / 4

def InRange (X : ℝ) (p : ℕ) : Prop := X / 10 ≤ p ∧ (p : ℝ) ≤ X

/-- The open interval between the two primes contains no prime. -/
structure Gap (p g : ℕ) : Prop where
  pos : 0 < g
  left : p.Prime
  right : (p + g).Prime
  empty : ∀ n : ℕ, p < n → n < p + g → ¬ n.Prime

def Isolated (p : ℕ) (R : ℝ) : Prop :=
  ∀ s : ℕ, s.Prime → s ≠ p → R < |(s : ℝ) - p|

def Symmetric (p g : ℕ) : Prop := g ∣ p - 1

/-- The two local choices in part (ii). The second asserts q ≡ -1. -/
def Signs (N g q : ℕ) : Prop :=
  ∀ t a : ℕ, t.Prime → t ^ a ∣ g →
    (¬ t ∣ N - 2 → q ≡ 1 [MOD t ^ a]) ∧ (t ∣ N - 2 → t ^ a ∣ q + 1)

/-- All the requirements on an individual witness in part (i).
Use the same positive c in all lower bounds by decreasing it if necessary. -/
structure Witness (X c : ℝ) (N g p q r : ℕ) : Prop where
  sum_left : N = (p + g) + q + r
  sum_right : N = p + (q + g) + r
  gapP : Gap p g
  gapQ : Gap q g
  primeR : r.Prime
  distinct : [p, p+g, q, q+g, r].Nodup
  size : ∀ t ∈ [p, p+g, q, q+g, r], InRange X t
  symmP : Symmetric p g
  symmQ : g.Coprime (N-2) → Symmetric q g
  isolated : ∀ t ∈ [p, p+g, q, q+g], Isolated t (c * H X)
  isolatedR : Isolated r (c * H₀ X)

def Many {α : Type*} (B : ℝ) (P : α → Prop) : Prop :=
  ∃ S : Finset α, B ≤ (S.card : ℝ) ∧ ∀ x ∈ S, P x

def Representations (X c B : ℝ) (N g : ℕ) (extra : ℕ → Prop) : Prop :=
  Many B fun p => Many B fun qr : ℕ × ℕ =>
    Witness X c N g p qr.1 qr.2 ∧ extra qr.1

structure Lengths (X c C : ℝ) (G : Finset ℕ) : Prop where
  count : c * H X ≤ G.card
  even : ∀ g ∈ G, Even g
  scale : ∀ g ∈ G, c * H X ≤ g ∧ (g : ℝ) ≤ C * H X

/-- A uniform lower bound of size at least X^(1-o(1)). -/
def NearLinear (B : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, X ^ (1 - ε) ≤ B X

/-- Published Theorem 1(i). In particular, G is chosen before N. -/
def Theorem1i : Prop :=
  ∃ (c C : ℝ) (B : ℝ → ℝ), 0 < c ∧ 0 < C ∧ NearLinear B ∧
    ∀ᶠ X : ℝ in atTop, ∃ G : Finset ℕ, Lengths X c C G ∧
      ∀ g ∈ G, ∀ N : ℕ, Target X N →
        Representations X c (B X) N g (fun _ => True)

/-- Published Theorem 1(ii). Both the square and the prescribed signs
are included, even though the former follows from the latter. -/
def Theorem1ii : Prop :=
  ∃ (c C : ℝ) (B : ℝ → ℝ), 0 < c ∧ 0 < C ∧ NearLinear B ∧
    ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, Target X N →
      ∃ G : Finset ℕ, Lengths X c C G ∧ ∀ g ∈ G,
        Representations X c (B X) N g (fun q => g ∣ q^2 - 1 ∧ Signs N g q)

end
end Goldbach
