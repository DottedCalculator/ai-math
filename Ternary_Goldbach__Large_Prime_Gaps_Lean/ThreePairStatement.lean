import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic

/-! # Three pairs of consecutive primes -/
namespace GoldbachPaper.Three
open Real
noncomputable section

def H₀ (X : ℝ) := log X * log (log X)

def H (X : ℝ) :=
  let L₁ := log X
  let L₂ := log L₁
  let L₃ := log L₂
  let L₄ := log L₃
  L₁ * L₂^2 * L₄ / L₃^2

def Counts (B : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X^(1-ε) ≤ B X

def Gaps (Y c : ℝ) (G : Finset ℕ) : Prop :=
  c*Y ≤ G.card ∧ ∀ g ∈ G, Even g ∧ c*Y ≤ g ∧ (g:ℝ) ≤ Y

def Consecutive (a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a < b ∧ ∀ s : ℕ, s.Prime → s ≤ a ∨ b ≤ s

def Six (X R : ℝ) (N g p q r : ℕ) : Prop :=
  N = p+q+r+g ∧
  (∀ a ∈ [p,q,r], Consecutive a (a+g)) ∧
  [p,p+g,q,q+g,r,r+g].Nodup ∧
  (∀ a ∈ [p,p+g,q,q+g,r,r+g], X/10 < a ∧ (a:ℝ) ≤ X) ∧
  (∀ a ∈ [p,p+g,q,q+g,r,r+g], ∀ s : ℕ, s.Prime → s ≠ a → R < |(s:ℝ)-a|) ∧
  g ∣ p-1 ∧ g ∣ q^2-1 ∧
  ∀ t b : ℕ, t.Prime → t^b ∣ g →
    (¬t ∣ N-2 → q ≡ 1 [MOD t^b]) ∧ (t ∣ N-2 → q+1 ≡ 0 [MOD t^b])

def ManyTriples (X R B : ℝ) (N g : ℕ) (extra : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ P : Finset ℕ, B ≤ P.card ∧ ∀ p ∈ P,
    ∃ T : Finset (ℕ × ℕ), B ≤ T.card ∧ ∀ qr ∈ T,
      Six X R N g p qr.1 qr.2 ∧ extra p qr.1 qr.2

def General : Prop :=
  ∃ (c : ℝ) (B : ℝ → ℝ), 0 < c ∧ Counts B ∧
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ G : Finset ℕ, Gaps (H₀ N) c G ∧
        ∀ g ∈ G, ManyTriples N (c*H₀ N) (B N) N g (fun _ _ _ => True)

def Factorial : Prop :=
  ∃ (c : ℝ) (B : ℝ → ℝ), 0 < c ∧ Counts B ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let N := n.factorial+3;
      ∃ G : Finset ℕ, Gaps (H N) c G ∧
        ∀ g ∈ G, g ∣ n.factorial ∧ ManyTriples N (c*H N) (B N) N g
          (fun p q r => ∀ a ∈ [p,p+g,q,q+g,r,r+g], a ≡ 1 [MOD g])

/-- The lower bound in §1.1, with the exponent coefficient equal to one. -/
def M (ν X : ℝ) :=
  let x := log X
  let L := log x
  let u := x / L^ν * exp (-√(log L))
  X * exp (-u)

def Quantitative : Prop :=
  ∀ ν : ℝ, 0 ≤ ν → ∃ c : ℝ, 0 < c ∧
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ G : Finset ℕ, Gaps (H₀ N) c G ∧
        ∀ g ∈ G, ManyTriples N (c*H₀ N) (M ν N) N g (fun _ _ _ => True)

def QuantitativeFactorial : Prop :=
  ∀ ν : ℝ, 0 ≤ ν → ∃ c : ℝ, 0 < c ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let N := n.factorial+3;
      ∃ G : Finset ℕ, Gaps (H N) c G ∧
        ∀ g ∈ G, g ∣ n.factorial ∧ ManyTriples N (c*H N) (M ν N) N g
          (fun p q r => ∀ a ∈ [p,p+g,q,q+g,r,r+g], a ≡ 1 [MOD g])

/-- Corollary 26. The upper endpoint of the second pair is q+g. -/
def FactorialGapPowers : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ ν : ℝ, 0 ≤ ν → ∃ c : ℝ, 0 < c ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let N := n.factorial+3;
      ∃ G : Finset ℕ, Gaps (H N) c G ∧
        ∀ g ∈ G, g^b ∣ n.factorial ∧ ManyTriples N (c*H N) (M ν N) N g
          (fun p q r => g^b ∣ p-1 ∧ g^b ∣ q+g-1 ∧ g^b ∣ r-1 ∧
            ∀ a ∈ [p,p+g,q,q+g,r,r+g], a ≡ 1 [MOD g])

/-- Condition (1.7). Requiring the inequality for every finite subset
of the exceptional primes is equivalent to bounding their whole sum. -/
def InProgression (A ν : ℝ) (N : ℕ) : Prop :=
  let x := log N
  let L := log x
  let T := exp (L * log (log L) / (2 * log L))
  let u := x / L^ν * exp (-√(log L))
  ∃ a : ℤ, ∃ b : ℕ, b.Coprime a.natAbs ∧ 1 ≤ b ∧ (b:ℝ) ≤ L^A ∧ |(a:ℝ)| ≤ x*L^A ∧
    ∀ P : Finset ℕ,
      (∀ r ∈ P, r.Prime ∧ T < r ∧ (r:ℝ) ≤ u ∧ ¬(r:ℤ) ∣ (b:ℤ)*N-a) →
        (∑ r ∈ P, 1/(r:ℝ)) ≤ A*log L/L

/-- The full scale in the last sentence of Theorem 22's first paragraph. -/
def UnderCondition : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ν : ℝ, 0 ≤ ν → ∃ c : ℝ, 0 < c ∧
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → InProgression A ν N →
      ∃ G : Finset ℕ, Gaps (H N) c G ∧
        ∀ g ∈ G, ManyTriples N (c*H N) (M ν N) N g (fun _ _ _ => True)

end
end GoldbachPaper.Three
