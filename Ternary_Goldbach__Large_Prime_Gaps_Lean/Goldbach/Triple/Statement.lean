import Goldbach.Assembly
import Goldbach.Scales

/-! # Three equal gaps in a ternary Goldbach representation -/
namespace Goldbach.Triple
open Filter
noncomputable section

def allOne (g p q r : ℕ) :=
  ∀ a ∈ [p,p+g,q,q+g,r,r+g], a ≡ 1 [MOD g]

structure SixPrimes (X R : ℝ) (N g p q r : ℕ) : Prop where
  first : N = (p+g)+q+r
  second : N = p+(q+g)+r
  third : N = p+q+(r+g)
  pGap : Pair p g R
  qGap : Pair q g R
  rGap : Pair r g R
  distinct : [p,p+g,q,q+g,r,r+g].Nodup
  size : ∀ s ∈ [p,p+g,q,q+g,r,r+g], X/10 < s ∧ (s:ℝ) ≤ X
  symmetric : g ∣ p-1
  signs : Signs N g q
  square : g ∣ q^2-1

def Triples (X R M : ℝ) (N g : ℕ) (extra : ℕ → ℕ → ℕ → Prop) : Prop :=
  Many M fun p => Many M fun qr : ℕ × ℕ =>
    SixPrimes X R N g p qr.1 qr.2 ∧ extra p qr.1 qr.2

structure Lengths (Y c : ℝ) (G : Finset ℕ) : Prop where
  count : c*Y ≤ G.card
  even : ∀ g ∈ G, Even g
  scale : ∀ g ∈ G, c*Y ≤ g ∧ (g:ℝ) ≤ Y

/-- Three equal gaps at the scale log N log log N. -/
def ThreePairs : Prop :=
  ∃ (c : ℝ) (M : ℝ → ℝ), 0 < c ∧ NearLinear M ∧
    ∀ᶠ N : ℕ in atTop, Odd N →
      ∃ G : Finset ℕ, Lengths (H₀ N) c G ∧ ∀ g ∈ G,
        Triples N (c*H₀ N) (M N) N g (fun _ _ _ => True)

/-- For N = n! + 3 the gaps have the larger scale H and all six
endpoints are 1 modulo g. -/
def FactorialPairs : Prop :=
  ∃ (c : ℝ) (M : ℝ → ℝ), 0 < c ∧ NearLinear M ∧
    ∀ᶠ n : ℕ in atTop, let N := n.factorial+3;
      ∃ G : Finset ℕ, Lengths (H N) c G ∧ ∀ g ∈ G,
        g ∣ n.factorial ∧ Triples N (c*H N) (M N) N g (allOne g)

lemma SixPrimes.all_one {X R : ℝ} {N g p q r : ℕ} (h : SixPrimes X R N g p q r)
    (hn : N ≡ 3 [MOD g]) : allOne g p q r := by
  have ht : 2 ≤ N := by have := h.pGap.gap.left.two_le; have := h.first; omega
  have hn' : N-2 ≡ 1 [MOD g] := by
    apply Nat.ModEq.add_left_cancel' 2
    rw [Nat.add_sub_of_le ht]; exact hn
  have hc : g.Coprime (N-2) := Nat.Coprime.symm (hn'.gcd_eq.trans (Nat.gcd_one_left _))
  have hp := (symmetric_iff_modEq h.pGap.gap.left.one_le).mp h.symmetric
  have hq := (symmetric_iff_modEq h.qGap.gap.left.one_le).mp (h.signs.symmetric hc)
  have hr := (third_residue h.first hp hq).symm.trans hn'
  intro t hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hp
  · exact Nat.add_modulus_modEq_iff.mpr hp
  · exact hq
  · exact Nat.add_modulus_modEq_iff.mpr hq
  · exact hr
  · exact Nat.add_modulus_modEq_iff.mpr hr

end
end Goldbach.Triple
