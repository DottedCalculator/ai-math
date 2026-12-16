import Goldbach.Local

/-!
# A fixed pattern for Theorem 1

For the two-prime case there is a shorter way to generate the positions in
§14. Start with a finite set of positive integers whose pairwise differences
divide the smaller endpoint. Translate by a common multiple and adjoin
that multiple. Every new difference divides the new smaller endpoint, and
all old differences continue to work.

Dilate by d = B j, where B is fixed and divisible by every difference and
all the small primes. D = d B is a single supplemental modulus for the
whole pattern. For each edge, d ∣ g ∣ D ∣ d². Thus g and D have exactly
the same set of prime divisors. This avoids any uniformity assumption on
the constants in an application of the asymptotic theorem with variable
prescribed divisor.
-/

namespace Goldbach
open Finset

/-- The gap attached to an ordered edge, in the original coordinates. -/
def width (e : Edge) : ℕ := e.2 - e.1

structure Pattern (S : Finset ℕ) : Prop where
  positive : ∀ i ∈ S, 0 < i
  aligned : ∀ e ∈ edges S, width e ∣ e.1

lemma exists_pattern (K : ℕ) : ∃ S : Finset ℕ, S.card = K ∧ Pattern S := by
  induction K with
  | zero => exact ⟨∅, rfl, by constructor <;> simp [edges]⟩
  | succ K ih =>
    obtain ⟨S,hS,hs⟩ := ih
    let A := (S.sup id).factorial
    have ha := Nat.factorial_pos (S.sup id)
    have hd : ∀ i ∈ S, i ∣ A := fun i hi =>
      Nat.dvd_factorial (hs.positive i hi) (le_sup (f := id) hi)
    have hnot : A ∉ S.image (A + ·) := by
      intro h
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      have := hs.positive i hi
      omega
    refine ⟨insert A (S.image (A + ·)), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hnot,card_image_of_injective _ (add_right_injective A),hS]
    · intro i hi
      simp only [mem_insert, mem_image] at hi
      rcases hi with rfl | ⟨j,_,rfl⟩ <;> unfold A <;> omega
    · rintro ⟨i,j⟩ hij
      simp only [mem_edges, mem_insert, mem_image] at hij
      change j - i ∣ i
      obtain ⟨hi,hj,hl⟩ := hij
      rcases hj with rfl | ⟨b,hb,rfl⟩
      · rcases hi with rfl | ⟨a,_,rfl⟩ <;> omega
      rcases hi with rfl | ⟨a,ha',rfl⟩
      · simpa using hd b hb
      rw [Nat.add_sub_add_left]
      have h : b - a ∣ a := hs.aligned (a,b) (mem_edges.mpr ⟨ha',hb,by dsimp; omega⟩)
      exact dvd_add (h.trans (hd a ha')) h

/-- Local data shared by the two rows, independent of the target. -/
structure Frame (S : Finset ℕ) (d D : ℕ) : Prop where
  dpos : 0 < d
  Dpos : 0 < D
  two : 2 ∣ d
  small : D ∣ d ^ 2
  bound : ∀ a ∈ S, a ≤ D
  multiple : ∀ a ∈ S, d ∣ a
  aligned : ∀ e ∈ edges S, width e ∣ e.1
  divides : ∀ e ∈ edges S, width e ∣ D

namespace Frame
variable {S : Finset ℕ} {d D : ℕ} {e : Edge}

lemma width_pos (he : e ∈ edges S) : 0 < width e :=
  Nat.sub_pos_of_lt (mem_edges.mp he).2.2

lemma dvd_width (F : Frame S d D) (he : e ∈ edges S) : d ∣ width e :=
  Nat.dvd_sub (F.multiple _ (mem_edges.mp he).2.1) (F.multiple _ (mem_edges.mp he).1)

lemma scale (F : Frame S d D) (he : e ∈ edges S) : d ≤ width e ∧ width e ≤ D :=
  ⟨Nat.le_of_dvd (width_pos he) (F.dvd_width he),Nat.le_of_dvd F.Dpos (F.divides _ he)⟩

lemma even (F : Frame S d D) (he : e ∈ edges S) : Even (width e) :=
  even_iff_two_dvd.mpr (F.two.trans (F.dvd_width he))

lemma coprime {n : ℕ} (F : Frame S d D) (he : e ∈ edges S) :
    (width e).Coprime n ↔ D.Coprime n := by
  constructor
  · intro h
    exact Nat.Coprime.of_dvd_left F.small ((Nat.Coprime.of_dvd_left (F.dvd_width he) h).pow_left 2)
  exact Nat.Coprime.of_dvd_left (F.divides _ he)

lemma aligned_right (F : Frame S d D) (he : e ∈ edges S) : width e ∣ e.2 := by
  have heq : width e + e.1 = e.2 := Nat.sub_add_cancel (mem_edges.mp he).2.2.le
  exact heq ▸ (show width e ∣ width e + e.1 from dvd_add dvd_rfl (F.aligned _ he))

lemma small_prime {p : ℕ} (F : Frame S d D) (hp : p.Prime) (hd : p ∣ D)
    {a : ℕ} (ha : a ∈ S) : p ∣ a :=
  (hp.dvd_of_dvd_pow (hd.trans F.small)).trans (F.multiple a ha)

end Frame

/-- Generate frames of arbitrarily large prescribed, but fixed, cardinality.
B also absorbs all primes at most P, including 2. -/
theorem frames (K P : ℕ) : ∃ B : ℕ, 0 < B ∧ (∀ p, p.Prime → p ≤ P → p ∣ B) ∧
    ∀ j : ℕ, 0 < j → ∃ S : Finset ℕ, S.card = K ∧ Frame S (B*j) (B*j*B) := by
  obtain ⟨T,hT,ht⟩ := exists_pattern K
  let M := max 2 (max P (T.sup id))
  let B := M.factorial
  have hB : 0 < B := Nat.factorial_pos _
  have hdiv : ∀ i ∈ T, i ∣ B := by
    intro i hi
    have h : i ≤ T.sup id := le_sup (f := id) hi
    exact Nat.dvd_factorial (ht.positive _ hi) (by unfold M; omega)
  refine ⟨B,hB,fun p hp h => Nat.dvd_factorial hp.pos (by unfold M; omega),?_⟩
  intro j hj
  let d := B * j
  have hd : 0 < d := Nat.mul_pos hB hj
  let S := T.image (d * ·)
  have hc : S.card = K := by
    rw [show S = T.image (d * ·) from rfl, card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hd h),hT]
  have both : ∀ e ∈ edges S, width e ∣ e.1 ∧ width e ∣ d * B := by
    rintro ⟨x,y⟩ he
    simp only [mem_edges,S,mem_image] at he
    obtain ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,hlt⟩ := he
    have h : b-a ∣ a := ht.aligned (a,b) (mem_edges.mpr ⟨ha,hb,(Nat.mul_lt_mul_left hd).mp hlt⟩)
    simp only [width,← Nat.mul_sub]
    exact ⟨Nat.mul_dvd_mul dvd_rfl h,Nat.mul_dvd_mul dvd_rfl (h.trans (hdiv a ha))⟩
  refine ⟨S,hc,hd,Nat.mul_pos hd hB,?_,?_,?_,?_,fun e he => (both _ he).1,fun e he => (both _ he).2⟩
  · exact dvd_mul_of_dvd_left (Nat.dvd_factorial (by decide : 0 < 2)
      (show 2 ≤ M from le_max_left ..)) j
  · rw [sq]
    exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_right B j)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact Nat.mul_le_mul_left d (Nat.le_of_dvd hB (hdiv b hb))
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact dvd_mul_right d b

end Goldbach
