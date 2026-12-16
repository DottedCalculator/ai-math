import Goldbach.Strings.Block
import Mathlib.Data.Finset.Sort

/-!
# Reflected strings of consecutive primes

A string with n gaps has n+1 primes. In the second string, the term
corresponding to the first prime in the first string is the largest.
-/
namespace Goldbach.Strings
open Filter Finset
noncomputable section

abbrev Vector (n : ℕ) := Fin n → ℕ
abbrev StringOf (n : ℕ) := Fin (n+1) → ℕ

variable {n : ℕ}

/-- Entire first string, including all prime-free open gaps. -/
structure Ascending (X c : ℝ) (d : ℕ) (g : Vector n) (P : StringOf n) : Prop where
  increasing : StrictMono P
  step : ∀ i : Fin n, P i.castSucc + g i = P i.succ
  consecutive : ∀ i : Fin n, Gap (P i.castSucc) (g i)
  primes : ∀ i, (P i).Prime
  size : ∀ i, InRange X (P i)
  isolated : ∀ i, Isolated (P i) (c * H X)
  residue : ∀ i, P i ≡ 1 [MOD d]

/-- Strict order in each row and strict separation of their ranges
ensure that all 2(n+1)+1 primes are different. -/
structure Reflected (X c : ℝ) (d N : ℕ) (g : Vector n)
    (P Q : StringOf n) (r : ℕ) : Prop where
  decreasing : StrictAnti Q
  step : ∀ i : Fin n, Q i.succ + g i = Q i.castSucc
  consecutive : ∀ i : Fin n, Gap (Q i.succ) (g i)
  primes : ∀ i, (Q i).Prime
  size : ∀ i, InRange X (Q i)
  isolated : ∀ i, Isolated (Q i) (c * H X)
  signs : ∀ i, Signs N d (Q i)
  square : ∀ i, d ∣ Q i ^ 2 - 1
  primeR : r.Prime
  sizeR : InRange X r
  isolatedR : Isolated r (c * H₀ X)
  separate : ∀ i j, P i < Q j
  last : ∀ i, Q i < r
  sum : ∀ i, N = P i + Q i + r

/-- For each of many distinct initial primes p we fix the full first
string and then count distinct completions (q,r). -/
def Solutions (X c M : ℝ) (d N : ℕ) (g : Vector n) : Prop :=
  Many M fun p : ℕ => ∃ P : StringOf n, P 0 = p ∧ Ascending X c d g P ∧
    Many M fun qr : ℕ × ℕ => ∃ Q : StringOf n, Q 0 = qr.1 ∧ Reflected X c d N g P Q qr.2

def GoodVector (X c : ℝ) (d : ℕ) (g : Vector n) : Prop :=
  ∀ i, c*H X ≤ g i ∧ (g i:ℝ) ≤ H X ∧ Even (g i) ∧ d ∣ g i

def StringTheorem : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (c : ℝ) (M : ℝ → ℝ), 0 < c ∧ NearLinear M ∧
      ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ c * H X →
        ∀ N : ℕ, Target X N →
          ∃ G : Finset (Vector n),
            c * (H X/d)^n ≤ G.card ∧ (G.card:ℝ) ≤ (H X/d)^n ∧
            ∀ g ∈ G, GoodVector X c d g ∧ Solutions X c (M X) d N g

/-- Encode the successive differences of the increasing enumeration. -/
def gaps {U : Finset ℕ} (hU : U.card = n+1) : Vector n :=
  fun i => U.orderEmbOfFin hU i.succ - U.orderEmbOfFin hU i.castSucc

lemma order_surj {U : Finset ℕ} (hU : U.card = n+1) {a : ℕ} (ha : a ∈ U) :
    ∃ i, U.orderEmbOfFin hU i = a := by
  change a ∈ Set.range (U.orderEmbOfFin hU)
  rwa [range_orderEmbOfFin]

lemma gaps_step {U : Finset ℕ} (hU : U.card = n+1) (i : Fin n) :
    U.orderEmbOfFin hU i.castSucc + gaps hU i = U.orderEmbOfFin hU i.succ :=
  Nat.add_sub_cancel' ((U.orderEmbOfFin hU).strictMono Fin.castSucc_lt_succ).le

lemma gaps_pos {U : Finset ℕ} (hU : U.card = n+1) (i : Fin n) : 0 < gaps hU i :=
  Nat.sub_pos_of_lt ((U.orderEmbOfFin hU).strictMono Fin.castSucc_lt_succ)

lemma no_between {U : Finset ℕ} (hU : U.card = n+1) (i : Fin n) {a : ℕ} (ha : a ∈ U)
    (h₁ : U.orderEmbOfFin hU i.castSucc < a) (h₂ : a < U.orderEmbOfFin hU i.succ) :
    False := by
  obtain ⟨j,rfl⟩ := order_surj hU ha
  have h₁' := (U.orderEmbOfFin hU).strictMono.lt_iff_lt.mp h₁
  have h₂' := (U.orderEmbOfFin hU).strictMono.lt_iff_lt.mp h₂
  simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h₁' h₂'
  omega

lemma gaps_inj {U V : Finset ℕ} (hU : U.card = n+1) (hV : V.card = n+1)
    (h : gaps hU = gaps hV)
    (hz : U.orderEmbOfFin hU 0 = V.orderEmbOfFin hV 0) : U = V := by
  have hi (i : Fin (n+1)) : U.orderEmbOfFin hU i = V.orderEmbOfFin hV i := by
    induction i using Fin.induction with
    | zero => exact hz
    | succ i ih => rw [←gaps_step hU,←gaps_step hV,h,ih]
  apply Finset.coe_injective
  rw [←range_orderEmbOfFin U hU,←range_orderEmbOfFin V hV]
  exact congrArg Set.range (funext hi)

lemma upper_count {X c : ℝ} {d : ℕ} (hh : 0 < H X) (hc : 0 < c) (hd : 0 < d)
    {G : Finset (Vector n)} (hg : ∀ g ∈ G, GoodVector X c d g) :
    (G.card:ℝ) ≤ (H X/d)^n := by
  let b := ⌊H X/d⌋₊
  have hdiv (g : Vector n) (h : g ∈ G) (i : Fin n) : g i/d * d = g i :=
    Nat.div_mul_cancel (hg g h i).2.2.2
  have ht : G.card ≤ (Fintype.piFinset (fun _ : Fin n => Icc 1 b)).card := by
    apply card_le_card_of_injOn (fun g i => g i / d)
    · intro g h
      apply Fintype.mem_piFinset.mpr
      intro i
      have hp : 0 < g i := Nat.cast_pos.mp ((mul_pos hc hh).trans_le (hg g h i).1)
      refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp (hg g h i).2.2.2) hd,?_⟩
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity),←Nat.cast_mul,hdiv g h i]
      exact (hg g h i).2.1
    intro g h g' h' he
    funext i
    exact (hdiv g h i).symm.trans
      ((congrArg (· * d) (congrFun he i)).trans (hdiv g' h' i))
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.card_Icc,Nat.add_sub_cancel] at ht
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) n

end
end Goldbach.Strings
