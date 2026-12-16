import Goldbach.Reduction
import Goldbach.Window

/-! # Exclusions at each prime of the preliminary sieve (§2 and §14) -/

namespace Goldbach
open Finset

/-- A representative of u - v modulo p. -/
def minusMod (p u v : ℕ) := u + (p - v % p)

lemma minusMod_spec {p : ℕ} (hp : 0 < p) (u v : ℕ) :
    minusMod p u v + v ≡ u [MOD p] := by
  have h : minusMod p u v + v % p = u + p := by
    unfold minusMod; have := Nat.mod_lt v hp; omega
  exact ((Nat.mod_modEq v p).symm.add_left _).trans (h ▸ Nat.add_modulus_modEq_iff.mpr .rfl)

def avoids (ex : ℕ → Finset ℕ) (p a : ℕ) : Prop :=
  ∀ b ∈ ex p, ¬ a ≡ b [MOD p]

def leftEx (S : Finset ℕ) (p : ℕ) := S.image (minusMod p 0)

def rightEx (T : Finset ℕ) (a : ℕ) (f : Edge → ℕ) (p : ℕ) :=
  T ∪ (edges T).image (fun e => minusMod p (f e) a)

/-- A position is a unit at every prime of Q. -/
def Allowed (σ : Side) (Q a : ℕ) (T : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Q → ∀ i ∈ T,
    match σ with
    | .first => ¬p ∣ a+i
    | .second => ¬a ≡ i [MOD p]

def Joint (Q a b N : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Q → ¬N ≡ a+b [MOD p]

variable {X τ δ : ℝ} {S T : Finset ℕ} {k d D Q a b z : ℕ} {f : Edge → ℕ}

lemma Admissible.left_size (F : Admissible X τ δ k d D S) (p : ℕ) :
    (leftEx S p).card ≤ cutoff k := by
  apply card_image_le.trans
  rw [F.count]; unfold cutoff; omega

lemma right_size (hT : T.card = k) (a : ℕ) (f : Edge → ℕ) (p : ℕ) :
    (rightEx T a f p).card ≤ cutoff k := by
  refine (card_union_le ..).trans ((Nat.add_le_add_left (card_image_le.trans (edges_card_le T)) _).trans ?_)
  rw [hT]; unfold cutoff; omega

lemma Frame.left_ok (F : Frame S d D) : ∀ p : ℕ, p.Prime → p ∣ D → avoids (leftEx S) p 1 := by
  intro p hp hd w hw he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  have hi' := F.small_prime hp hd hi
  have hz := (he.add_right i).trans (minusMod_spec hp.pos 0 i)
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left hi').mpr (Nat.modEq_zero_iff_dvd.mp hz))

lemma Frame.right_ok (F : Frame S d D) (hT : T ⊆ S) (ha : a ≡ 1 [MOD D])
    (hu : D.Coprime z) (hz : ∀ e ∈ edges T, Compatible D (f e) z) :
    ∀ p : ℕ, p.Prime → p ∣ D → avoids (rightEx T a f) p z := by
  intro p hp hd w hw he
  rcases mem_union.mp hw with hw | hw
  · have hn := hp.coprime_iff_not_dvd.mp (hu.of_dvd_left hd)
    exact hn ((he.dvd_iff dvd_rfl).mpr (F.small_prime hp hd (hT hw)))
  obtain ⟨e,he',rfl⟩ := mem_image.mp hw
  have hh := (he.add_right a).trans (minusMod_spec hp.pos (f e) a)
  rw [add_comm z] at hh
  exact (hz e he').avoid p hp hd (hh.symm.trans ((ha.of_dvd hd).add_right z))

lemma allowed_left (h : ∀ p : ℕ, p.Prime → p ∣ Q → avoids (leftEx S) p a) :
    Allowed .first Q a S := by
  intro p hp hd i hi
  change ¬ p ∣ a+i
  intro hi'
  apply h p hp hd _ (mem_image_of_mem (minusMod p 0) hi)
  exact Nat.ModEq.add_right_cancel' i (hi'.modEq_zero_nat.trans (minusMod_spec hp.pos 0 i).symm)

lemma allowed_right (h : ∀ p : ℕ, p.Prime → p ∣ Q → avoids (rightEx T a f) p b) :
    Allowed .second Q b T ∧ ∀ e ∈ edges T, Joint Q a b (f e) := by
  refine ⟨fun p hp hd i hi => h p hp hd i (mem_union_left _ hi),?_⟩
  intro e he p hp hd hn
  apply h p hp hd _ (mem_union_right T (mem_image_of_mem (fun e => minusMod p (f e) a) he))
  rw [add_comm a] at hn
  exact Nat.ModEq.add_right_cancel' a (hn.symm.trans (minusMod_spec hp.pos _ _).symm)

lemma Allowed.subset {σ : Side} (h : Allowed σ Q a S) (hT : T ⊆ S) : Allowed σ Q a T :=
  fun p hp hd i hi => h p hp hd i (hT hi)

end Goldbach
