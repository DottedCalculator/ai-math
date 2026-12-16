import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Theorem 1, pages 1–2 of Alexander Wang's paper

This file states the target using Mathlib alone. It can be read and
typechecked independently of the proof archive. CheckGoldbach.lean proves
that the statements inside the archive are equivalent to the two below.

For the published version see
https://github.com/DottedCalculator/ai-math/blob/a6dc748952a7cb9c9667d4847f56d704976c61da/Ternary_Goldbach__Large_Prime_Gaps.pdf
-/

namespace GoldbachPaper
open Real
noncomputable section

def H (X : ℝ) : ℝ :=
  let L₁ := log X
  let L₂ := log L₁
  let L₃ := log L₂
  let L₄ := log L₃
  L₁ * L₂^2 * L₄ / L₃^2

def H₀ (X : ℝ) : ℝ := log X * log (log X)

/-- B is a uniform lower bound of size at least X^(1−o(1)). -/
def CountBound (B : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ X : ℝ, Y ≤ X → X^(1-ε) ≤ B X

def Lengths (X c C : ℝ) (G : Finset ℕ) : Prop :=
  c * H X ≤ G.card ∧
  ∀ g ∈ G, Even g ∧ c * H X ≤ g ∧ (g:ℝ) ≤ C * H X

def Consecutive (u v : ℕ) : Prop :=
  u.Prime ∧ v.Prime ∧ u < v ∧ ∀ s : ℕ, s.Prime → s ≤ u ∨ v ≤ s

def Isolated (u : ℕ) (radius : ℝ) : Prop :=
  ∀ s : ℕ, s.Prime → s ≠ u → radius < |(s:ℝ) - u|

/-- Conditions on the five primes for a single representation. -/
def FivePrimes (X c : ℝ) (N g p q r : ℕ) : Prop :=
  N = (p+g) + q + r ∧ N = p + (q+g) + r ∧
  Consecutive p (p+g) ∧ Consecutive q (q+g) ∧ r.Prime ∧
  [p,p+g,q,q+g,r].Nodup ∧
  (∀ t ∈ [p,p+g,q,q+g,r], X/10 ≤ t ∧ (t:ℝ) ≤ X) ∧
  g ∣ p-1 ∧ (Nat.gcd g (N-2) = 1 → g ∣ q-1) ∧
  (∀ t ∈ [p,p+g,q,q+g], Isolated t (c * H X)) ∧
  Isolated r (c * H₀ X)

/-- There are at least B distinct p, each with at least B distinct pairs
(q,r). The predicate E is the extra condition on q in part (ii). -/
def Representations (X c B : ℝ) (N g : ℕ) (E : ℕ → Prop) : Prop :=
  ∃ P : Finset ℕ, B ≤ P.card ∧ ∀ p ∈ P,
    ∃ S : Finset (ℕ × ℕ), B ≤ S.card ∧ ∀ qr ∈ S,
      FivePrimes X c N g p qr.1 qr.2 ∧ E qr.1

/-- The last congruence says q is −1 modulo the indicated prime power. -/
def Signed (N g q : ℕ) : Prop :=
  g ∣ q^2 - 1 ∧ ∀ t a : ℕ, t.Prime → t^a ∣ g →
    (¬t ∣ N-2 → q ≡ 1 [MOD t^a]) ∧ (t ∣ N-2 → q+1 ≡ 0 [MOD t^a])

/-- Part (i). One family G must work for every eligible N. -/
def PartI : Prop :=
  ∃ (c C : ℝ) (B : ℝ → ℝ), 0 < c ∧ 0 < C ∧ CountBound B ∧
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ G : Finset ℕ, Lengths X c C G ∧ ∀ g ∈ G,
        ∀ N : ℕ, Odd N → X ≤ N → (N:ℝ) ≤ 5*X/4 →
          Representations X c (B X) N g (fun _ => True)

/-- Part (ii). The family G can depend on N. The signs are prescribed. -/
def PartII : Prop :=
  ∃ (c C : ℝ) (B : ℝ → ℝ), 0 < c ∧ 0 < C ∧ CountBound B ∧
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ N : ℕ, Odd N → X ≤ N → (N:ℝ) ≤ 5*X/4 →
        ∃ G : Finset ℕ, Lengths X c C G ∧ ∀ g ∈ G,
          Representations X c (B X) N g (Signed N g)

def Theorem1 : Prop := PartI ∧ PartII

end
end GoldbachPaper
