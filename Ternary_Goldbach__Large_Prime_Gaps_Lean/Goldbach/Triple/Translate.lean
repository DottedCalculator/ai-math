import Goldbach.Triple.Residues
import Goldbach.FiniteCover

/-! # One translation for three windows when N is 3 modulo each sieving prime

At a free odd prime try the centres a, a, 3−2a. The last centre has
slope −2, so we count its possible survivors in the reverse direction.
-/
namespace Goldbach.Triple
open Finset Translation
noncomputable section
open Classical

def half (p n : ℕ) := (p/2+1)*n

variable {A D p q t n a b c z u N : ℕ} {S : Finset ℕ}

lemma half_spec (hp : p.Prime) (hn : p ≠ 2) (a : ℕ) :
    half p a + half p a ≡ a [MOD p] := by
  have h := hp.odd_of_ne_two hn
  rw [Nat.odd_iff] at h
  have he : (p/2+1)+(p/2+1) = p+1 := by omega
  rw [half,←add_mul,he,add_mul,one_mul]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_right ..)

lemma half_inv (hp : p.Prime) (hn : p ≠ 2) (h : a+a ≡ b [MOD p]) :
    a ≡ half p b [MOD p] := by
  have he := h.mul_left (p/2+1)
  rw [mul_add] at he
  exact (half_spec hp hn a).symm.trans he

def bans (S : Finset ℕ) (p : ℕ) :=
  (leftEx S p ∪ S) ∪ S.image (fun i => half p (3+i))

lemma bans_size (S : Finset ℕ) (p : ℕ) : (bans S p).card ≤ 3*S.card := by
  have h : (leftEx S p).card ≤ S.card := card_image_le
  have he := (card_union_le (leftEx S p) S).trans (Nat.add_le_add_right h _)
  exact (card_union_le ..).trans ((Nat.add_le_add he card_image_le).trans (by omega))

lemma trial (hp : p.Prime) (hn : p ≠ 2) (ha : avoids (bans S) p a) :
    Safe S p a a (minusMod p 3 (a+a)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi hd
    have he := mem_image_of_mem (minusMod p 0) hi
    apply ha _ (mem_union_left _ (mem_union_left _ he))
    exact Nat.ModEq.add_right_cancel' i (hd.modEq_zero_nat.trans (minusMod_spec hp.pos 0 i).symm)
  · exact fun i hi => ha _ (mem_union_left _ (mem_union_right _ hi))
  intro i hi hd
  apply ha _ (mem_union_right _ (mem_image_of_mem (fun i => half p (3+i)) hi))
  apply half_inv hp hn
  have he := (minusMod_spec hp.pos 3 (a+a)).add_right i
  rw [show minusMod p 3 (a+a)+(a+a)+i = (minusMod p 3 (a+a)+i)+(a+a) by omega] at he
  exact (Nat.add_modEq_right_iff.mpr hd).symm.trans he

def activeShift (S : Finset ℕ) (D z t p : ℕ) :=
  z < p ∧ ¬p ∣ D ∧ avoids (bans S) p (centerShift D t)

def reverseValues (D z : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (t p : ℕ) : ℕ :=
  if z < p ∧ ¬p ∣ D ∧ avoids (bans S) p (centerShift D t) then minusMod p 3 (centerShift D t + centerShift D t) else f p

def Plan.translate (P : Plan N A q b S) (hD : A ∣ D) (hz : 2 ≤ z)
    (hN : ∀ p : ℕ, p.Prime → p ∣ q → N ≡ 3 [MOD p]) (t : ℕ) : Plan N A q b S where
  a := prescribe D z (bans S) P.a t
  b := prescribe D z (bans S) P.b t
  c := reverseValues D z S P.c t
  fixed₁ := fun p hp => by simp [prescribe,hp.trans hD,P.fixed₁ p hp]
  fixed₂ := fun p hp => by simp [prescribe,hp.trans hD,P.fixed₂ p hp]
  safe := by
    intro p hp hm
    by_cases he : activeShift S D z t p <;> unfold activeShift at he
    · have hn : p ≠ 2 := by have := he.1; omega
      simpa only [prescribe,reverseValues,ite_eq_left he] using
        (trial hp hn he.2.2 : Safe S p _ _ _)
    simpa only [prescribe,reverseValues,ite_eq_right he] using P.safe p hp hm
  sum := by
    intro p hp hm
    by_cases he : activeShift S D z t p <;> unfold activeShift at he
    · simp only [prescribe,reverseValues,ite_eq_left he]
      rw [add_comm]
      exact (minusMod_spec hp.pos _ _).trans (hN _ hp hm).symm
    simpa only [prescribe,reverseValues,ite_eq_right he] using P.sum p hp hm

end
end Goldbach.Triple
