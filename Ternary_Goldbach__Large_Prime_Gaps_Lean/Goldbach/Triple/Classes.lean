import Goldbach.Sieve
import Goldbach.Weights.RowGeometry

/-! # Congruence conditions for a triple of rows -/
namespace Goldbach.Triple
open Finset Weights

def Admitted (σ : Side) (A Q J : ℕ) (S : Finset ℕ) (a : ℕ) : Prop :=
  Sparse A Q a J ∧ Allowed σ Q a S

def Classes (N A Q J : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a b c : ℕ, a+b+c ≡ N [MOD Q] ∧ a ≡ 1 [MOD A] ∧ Signs N A b ∧
    Admitted .first A Q J S a ∧ Admitted .second A Q J S b ∧ Admitted .first A Q J S c

variable {σ : Side} {S : Finset ℕ} {a b d A Q J : ℕ}

lemma Admitted.move (h : Admitted σ A Q J S a) (he : b ≡ a [MOD Q]) :
    Admitted σ A Q J S b := by
  refine ⟨fun x hx hm => h.1 x hx (hm.trans he),?_⟩
  intro p hp hd i hi
  have ht := h.2 p hp hd i hi
  have hb := he.of_dvd hd
  cases σ with
  | first => exact fun h' => ht (((hb.add_right i).dvd_iff dvd_rfl).mp h')
  | second => exact fun h' => ht (hb.symm.trans h')

lemma round_to_class (h : 0 < Q) (a b : ℕ) :
    b + (minusMod Q a b)%Q ≡ a [MOD Q] := by
  rw [add_comm]
  exact ((Nat.mod_modEq _ Q).add_right b).trans (minusMod_spec h _ _)

end Goldbach.Triple
