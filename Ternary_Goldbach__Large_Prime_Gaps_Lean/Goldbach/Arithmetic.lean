import Goldbach.Statement

/-!
# Arithmetic of the two rows

All results in this file are unconditional. In particular the coprimality
hypothesis in Theorem 1(i) is necessary as soon as the third prime exceeds
the gap, and the prime-power prescription in (ii) implies both stated
divisibilities.
-/

namespace Goldbach
variable {p q r g N a b d : ℕ}

lemma symmetric_iff_modEq (h : 1 ≤ p) : Symmetric p g ↔ p ≡ 1 [MOD g] := by
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h]
  rfl

lemma symmetric_iff_gcd (h : 1 ≤ p) :
    Symmetric p g ↔ Nat.gcd (p - 1) (p + g - 1) = g := by
  rw [show p + g - 1 = p - 1 + g by omega, add_comm (p-1),
    Nat.gcd_add_self_right, Nat.gcd_comm, Nat.gcd_eq_left_iff_dvd]
  rfl

lemma Gap.even_of_two_lt (h : Gap p g) (hp : 2 < p) : Even g := by
  have ha := h.left.eq_two_or_odd
  have hb := h.right.eq_two_or_odd
  rw [Nat.even_iff]
  omega

lemma Signs.of_dvd (h : Signs N g q) (hd : d ∣ g) : Signs N d q :=
  fun t k ht hk => h t k ht (hk.trans hd)

lemma Signs.transfer (h : Signs N g q) (h' : a ≡ q [MOD g]) : Signs N g a := by
  intro t k ht hk
  obtain ⟨hp,hm⟩ := h _ _ ht hk
  have h₁ := h'.of_dvd hk
  exact ⟨fun hh => h₁.trans (hp hh), fun hh =>
    ((h₁.add_right 1).dvd_iff dvd_rfl).mpr (hm hh)⟩

lemma Signs.square (h : Signs N g q) : g ∣ q ^ 2 - 1 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro t a ht ha
  obtain ⟨h₁, h₂⟩ := h t a ht ha
  by_cases hd : t ∣ N - 2
  · have hm : q + 1 ≡ 0 [MOD t ^ a] := (h₂ hd).modEq_zero_nat
    have hq := hm.mul_left q
    rw [mul_add, mul_one, mul_zero] at hq
    have he : q ^ 2 ≡ 1 [MOD t ^ a] := by
      apply Nat.ModEq.add_right_cancel' q
      rw [sq, add_comm 1]
      exact hq.trans hm.symm
    exact he.symm.dvd'
  · have he := (h₁ hd).pow 2
    rw [one_pow] at he
    exact he.symm.dvd'

lemma Signs.symmetric (h : Signs N g q) (hc : g.Coprime (N - 2)) : Symmetric q g := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro t a ht ha
  cases a with
  | zero => simp
  | succ i =>
    have hd : t ∣ g := (dvd_pow_self t (Nat.succ_ne_zero i)).trans ha
    exact ((h _ _ ht ha).1 (ht.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left hd hc))).symm.dvd'

lemma third_residue (hs : N = (p + g) + q + r)
    (hp : p ≡ 1 [MOD g]) (hq : q ≡ 1 [MOD g]) : N - 2 ≡ r [MOD g] := by
  have h : N ≡ 2 + r [MOD g] := by
    rw [hs]
    exact ((Nat.add_modulus_modEq_iff.mpr hp).add hq).add_right r
  have hp' : 1 ≤ p ∨ g = 1 := by
    by_cases hz : p = 0
    · subst p
      exact Or.inr (Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp hp.symm))
    exact Or.inl (by omega)
  have hq' : 1 ≤ q ∨ g = 1 := by
    by_cases hz : q = 0
    · subst q
      exact Or.inr (Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp hq.symm))
    exact Or.inl (by omega)
  by_cases hg : g = 1
  · subst g; exact Nat.modEq_one
  apply Nat.ModEq.add_left_cancel' 2
  rwa [Nat.add_sub_of_le (by omega : 2 ≤ N)]

lemma both_symmetric_necessary (hs : N = (p + g) + q + r) (hp : Gap p g)
    (hq : Gap q g) (hr : r.Prime) (hgr : g < r)
    (sp : Symmetric p g) (sq' : Symmetric q g) : g.Coprime (N-2) := by
  have he := third_residue hs ((symmetric_iff_modEq hp.left.one_le).mp sp)
    ((symmetric_iff_modEq hq.left.one_le).mp sq')
  have hrg : r.Coprime g := hr.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hp.pos h).not_gt hgr)
  exact Nat.Coprime.symm (he.gcd_eq.trans hrg)

lemma Witness.second_symmetry_iff {X c : ℝ} (w : Witness X c N g p q r) (hgr : g < r) :
    Symmetric q g ↔ g.Coprime (N-2) :=
  ⟨both_symmetric_necessary w.sum_left w.gapP w.gapQ w.primeR hgr w.symmP, w.symmQ⟩

end Goldbach
