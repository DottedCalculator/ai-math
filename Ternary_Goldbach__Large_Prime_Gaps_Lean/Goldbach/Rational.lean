import Goldbach.Schur
import Mathlib.Data.Rat.Lemmas

/-!
# Arithmetic of the rational Gram matrix

Rather than enumerating the prime components of the frequencies in §7,
group by L = lcm(den r, den s). For fixed r and fixed denominators e
of s and h of r-s, there are at most gcd(e,h) possible s in [0,1).
-/
namespace Goldbach.Rational
open Finset
noncomputable section

lemma scaled_integer {v : ℚ} {k : ℕ} (h : v.den ∣ k) :
    ∃ z : ℤ, (k:ℚ)*v = (z:ℚ) := by
  obtain ⟨m,rfl⟩ := h
  refine ⟨(m:ℤ)*v.num,?_⟩
  have hn : (v.den:ℚ) ≠ 0 := by exact_mod_cast v.den_nz
  have he := (div_eq_iff hn).mp v.num_div_den
  push_cast; rw [he]; ring

lemma frac_unique {s t : ℚ} {k : ℕ} (hk : 0 < k)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : (s-t).den ∣ k)
    (h : ⌊(k:ℚ)*s⌋₊ = ⌊(k:ℚ)*t⌋₊) : s = t := by
  have hs1 := Nat.floor_le (show (0:ℚ) ≤ k*s by positivity)
  have ht1 := Nat.floor_le (show (0:ℚ) ≤ k*t by positivity)
  have hs2 := Nat.lt_floor_add_one ((k:ℚ)*s)
  have ht2 := Nat.lt_floor_add_one ((k:ℚ)*t)
  rw [h] at hs1 hs2
  obtain ⟨z,hz⟩ := scaled_integer hd
  have h1 : (-1:ℚ) < z := by linarith
  have h2 : (z:ℚ) < 1 := by linarith
  have hz₁ : -1 < z := by exact_mod_cast h1
  have hz₂ : z < 1 := by exact_mod_cast h2
  have hzero : z = 0 := by omega
  rw [hzero,Int.cast_zero] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))

lemma same_den {s t : ℚ} {k : ℕ} (hs : s.den = k) (ht : t.den = k) : (s-t).den ∣ k := by
  exact (Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd (dvd_of_eq hs) (dvd_of_eq ht))

lemma common_lcm (r s : ℚ) : Nat.lcm s.den (r-s).den = Nat.lcm r.den s.den := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (Nat.dvd_lcm_right ..) (Rat.sub_den_dvd_lcm ..)
  exact Nat.lcm_dvd (by simpa using Rat.add_den_dvd_lcm s (r-s)) (Nat.dvd_lcm_left ..)

theorem fiber_card (r : ℚ) {e h : ℕ} (he : 0 < e)
    (T : Finset ℚ) (ht : ∀ s ∈ T, s ∈ Set.Ico (0:ℚ) 1 ∧ s.den = e ∧ (r-s).den = h) :
    T.card ≤ Nat.gcd e h := by
  let k := Nat.gcd e h
  have hk : 0 < k := Nat.gcd_pos_of_pos_left _ he
  have hk' : 0 < (k:ℚ) := by positivity
  rw [← Finset.card_range (Nat.gcd e h)]
  apply card_le_card_of_injOn (fun s => ⌊(k:ℚ)*s⌋₊)
  · intro s hs
    obtain ⟨h₁,h₂⟩ := (ht s hs).1
    exact mem_range.mpr ((Nat.floor_lt (by positivity : (0:ℚ) ≤ k*s)).mpr
      (mul_lt_of_lt_one_right hk' h₂))
  intro s hs t ht' hf
  obtain ⟨hs₁,hs₂,hs₃⟩ := ht s hs
  obtain ⟨ht₁,ht₂,ht₃⟩ := ht t ht'
  apply frac_unique hk hs₁.1 ht₁.1 _ hf
  apply Nat.dvd_gcd (same_den hs₂ ht₂)
  rw [show s-t = (r-t)-(r-s) by ring]
  exact same_den ht₃ hs₃

def level (r s : ℚ) := Nat.lcm r.den s.den / r.den

theorem level_mul (r s : ℚ) : r.den * level r s = Nat.lcm r.den s.den :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_left ..)

lemma level_pos (r s : ℚ) : 0 < level r s :=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos r.den_pos s.den_pos) (Nat.dvd_lcm_left ..)) r.den_pos

lemma level_le (r s : ℚ) : level r s ≤ s.den := by
  apply le_of_mul_le_mul_left _ r.den_pos
  rw [level_mul]
  exact Nat.le_of_dvd (Nat.mul_pos r.den_pos s.den_pos) (Nat.lcm_dvd_mul ..)

end
end Goldbach.Rational
