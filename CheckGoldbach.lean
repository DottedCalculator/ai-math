import GoldbachTheorem1
import Verified

/-!
# Check the public statement against the proof

Put GoldbachLean-Strings.zip, GoldbachTheorem1.lean and CheckGoldbach.lean
together in a fresh folder. With elan, Git, Python 3, unzip, tar and xz
installed, run these commands from that folder.

    unzip GoldbachLean-Strings.zip
    cd GoldbachLean
    bash scripts/verify.sh
    lake env lean -R .. -o .lake/build/lib/lean/GoldbachTheorem1.olean ../GoldbachTheorem1.lean
    lake env lean -R .. ../CheckGoldbach.lean

The first file imports only Mathlib. Read its definitions against pages
1–2. This file checks both directions of the correspondence and then proves
the public theorem using the proof in the archive.

Lean should print the public theorem without hypotheses and report only
propext, Classical.choice and Quot.sound. For an additional replay of the
proof archive in a fresh Lean kernel environment, use the command
`lake env leanchecker --fresh ReflectedStrings` after building.
-/

namespace GoldbachPaper
open Filter

private theorem consecutive_iff (p g : ℕ) :
    Goldbach.Gap p g ↔ Consecutive p (p+g) := by
  constructor
  · intro h
    refine ⟨h.left,h.right,Nat.lt_add_of_pos_right h.pos,?_⟩
    intro s hs
    by_cases hi : s ≤ p
    · exact Or.inl hi
    exact Or.inr (le_of_not_gt fun h' => h.empty s (lt_of_not_ge hi) h' hs)
  rintro ⟨hp,hq,hle,h⟩
  exact ⟨by omega,hp,hq,fun s hl hu hs => by have := h s hs; omega⟩

private theorem primes_iff (X c : ℝ) (N g p q r : ℕ) :
    Goldbach.Witness X c N g p q r ↔ FivePrimes X c N g p q r := by
  unfold FivePrimes
  rw [←consecutive_iff,←consecutive_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩

private theorem lengths_iff (X c C : ℝ) (G : Finset ℕ) :
    Goldbach.Lengths X c C G ↔ Lengths X c C G := by
  constructor
  · intro h
    exact ⟨h.count,fun g hg => ⟨h.even _ hg,h.scale _ hg⟩⟩
  rintro ⟨h,u⟩
  exact ⟨h,fun g hg => (u g hg).1,fun g hg => (u g hg).2⟩

private theorem counts_iff (B : ℝ → ℝ) : Goldbach.NearLinear B ↔ CountBound B := by
  simp only [Goldbach.NearLinear,CountBound,eventually_atTop]

private theorem representations_iff (X c B : ℝ) (N g : ℕ) (E : ℕ → Prop) :
    Goldbach.Representations X c B N g E ↔ Representations X c B N g E := by
  simp only [Goldbach.Representations,Goldbach.Many,Representations,primes_iff]

private theorem signs_eq (N g : ℕ) :
    (fun q => g ∣ q^2 - 1 ∧ Goldbach.Signs N g q) = Signed N g := by
  funext q
  simp only [Goldbach.Signs,Signed,Nat.modEq_zero_iff_dvd]

theorem partI_iff : Goldbach.Theorem1i ↔ PartI := by
  simp only [Goldbach.Theorem1i,PartI,counts_iff,eventually_atTop,lengths_iff,
    Goldbach.Target,and_imp,representations_iff]

theorem partII_iff : Goldbach.Theorem1ii ↔ PartII := by
  simp only [Goldbach.Theorem1ii,PartII,counts_iff,eventually_atTop,lengths_iff,
    Goldbach.Target,and_imp,representations_iff,signs_eq]

theorem same_statement : (Goldbach.Theorem1i ∧ Goldbach.Theorem1ii) ↔ Theorem1 :=
  and_congr partI_iff partII_iff

theorem checked : Theorem1 := same_statement.mp Goldbach.theorem1

#print PartI
#print PartII
#check GoldbachPaper.checked
#print axioms GoldbachPaper.same_statement
#print axioms GoldbachPaper.checked

end GoldbachPaper
