import Goldbach.Sieve
import Mathlib.NumberTheory.Primorial

/-!
# Preliminary sieve, finite part (§2)

Average the translation over exactly z consecutive choices. A position j
with a free prime divisor in (z,u] is restored for at most K translations,
regardless of how many prime divisors j has. This pointwise argument avoids
summing a restoration error over all primes. We handle the exceptional
positions (no free divisor) separately.
-/

namespace Goldbach
open Finset

/-- A one-dimensional sieve estimate with one forbidden class per prime. -/
def CutoffBound (z : ℕ) (B : ℝ) : Prop :=
  ∀ f : ℕ → ℕ, ∀ T : Finset ℕ, T ⊆ range z →
    (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ≤ z → ¬t ≡ f p [MOD p]) →
    (T.card : ℝ) ≤ B

namespace Translation

variable {k K D u z Q a p i : ℕ} {ex : ℕ → Finset ℕ}

def Free (D z u j p : ℕ) : Prop :=
  p.Prime ∧ z < p ∧ p ≤ u ∧ ¬p ∣ D ∧ p ∣ j

open scoped Classical in
noncomputable def exceptional (D z u : ℕ) : Finset ℕ :=
  (Icc 1 (6*D)).filter (fun j => ¬∃ p, Free D z u j p)

def centerShift (D t : ℕ) := 2*D+1+t

def Possible (D z u : ℕ) (ex : ℕ → Finset ℕ) (a : ℕ → ℕ) (j t : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ≤ z → ¬t ≡ minusMod p (a p + j) (2*D+1) [MOD p]) ∧
  (∀ p : ℕ, Free D z u j p → ¬avoids ex p (centerShift D t))

lemma fill (hp : K < p) (h : (ex p).card ≤ K) : ∃ w, avoids ex p w := by
  have hcard : ((ex p).image (· % p)).card < (range p).card := by
    rw [card_range]
    exact card_image_le.trans_lt (h.trans_lt hp)
  obtain ⟨w,hw,havoid⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨w,fun b hb he => havoid (mem_image.mpr ⟨b,hb,?_⟩)⟩
  exact Eq.trans he.symm (Nat.mod_eq_of_lt (mem_range.mp hw))

lemma local_values (hsize : ∀ t, (ex t).card ≤ K)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ K → p ∣ D)
    (hok : ∀ t : ℕ, t.Prime → t ∣ D → avoids ex t a) :
    ∃ v : ℕ → ℕ, (∀ p, p ∣ D → v p = a) ∧ ∀ p : ℕ, p.Prime → avoids ex p (v p) := by
  have aux : ∀ p : ℕ, ∃ w : ℕ, (p ∣ D → w = a) ∧ (p.Prime → avoids ex p w) := by
    intro p
    by_cases hd : p ∣ D
    · exact ⟨a,fun _ => rfl,fun hp => hok p hp hd⟩
    by_cases hp : p.Prime
    · obtain ⟨w,hw⟩ := fill (lt_of_not_ge (fun h => hd (hsmall p hp h))) (hsize p)
      exact ⟨w,fun h => (hd h).elim,fun _ => hw⟩
    exact ⟨0,fun h => (hd h).elim,fun h => (hp h).elim⟩
  choose v hv using aux
  exact ⟨v,fun p => (hv p).1,fun p => (hv p).2⟩

open scoped Classical in
noncomputable def prescribe (D z : ℕ) (ex : ℕ → Finset ℕ) (v : ℕ → ℕ) (t p : ℕ) : ℕ :=
  if z < p ∧ ¬p ∣ D ∧ avoids ex p (centerShift D t) then centerShift D t else v p

lemma recover (hQ : Q ≠ 0) (hD : D ∣ Q)
    {v : ℕ → ℕ} (hv : ∀ p, p ∣ D → v p = a) :
    ∃ b : ℕ, b ≡ a [MOD D] ∧ ∀ p : ℕ, p.Prime → p ∣ Q → b ≡ v p [MOD p] := by
  obtain ⟨b,hb⟩ := crt_powers Q hQ v
  have hpow : ∀ t n : ℕ, t.Prime → t^n ∣ D → b ≡ a [MOD t^n] := by
    intro t n ht hn
    by_cases h : n = 0
    · subst n; rw [pow_zero]; exact Nat.modEq_one
    have htv := hv t ((dvd_pow_self _ h).trans hn)
    rw [← htv]
    exact hb t n ht (hn.trans hD)
  refine ⟨b,?_,fun p hp hd => by simpa using hb p 1 hp (by simpa)⟩
  rcases le_total b a with h | h
  · rw [Nat.modEq_iff_dvd' h,Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun t n ht hn => (hpow t n ht hn).dvd'
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' h,Nat.dvd_iff_prime_pow_dvd_dvd]
  exact fun t n ht hn => (hpow t n ht hn).symm.dvd'

lemma congr_control_at {v : ℕ → ℕ} {t b x s j : ℕ} (hzu : z ≤ u)
    (huQ : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hb : ∀ p : ℕ, p.Prime → p ∣ Q → (p ≤ z ∨ p ∣ j) → b ≡ prescribe D z ex v t p [MOD p])
    (hx : x ≡ b [MOD Q]) (hs : Q.Coprime s)
    (he : s + centerShift D t = x + j) : Possible D z u ex v j t := by
  constructor
  · intro p hp hpz ht
    have hd := huQ p hp (hpz.trans hzu)
    have ha : x ≡ v p [MOD p] := by
      simpa [prescribe,not_lt.mpr hpz] using (hx.of_dvd hd).trans (hb p hp hd (Or.inl hpz))
    have hu : centerShift D t ≡ v p + j [MOD p] := by
      rw [centerShift,add_comm]
      exact (ht.add_right _).trans (minusMod_spec hp.pos _ _)
    have hh : s + centerShift D t ≡ 0 + centerShift D t [MOD p] := by
      rw [he,zero_add]; exact (ha.add_right j).trans hu.symm
    exact hp.coprime_iff_not_dvd.mp (hs.of_dvd_left hd)
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hh))
  · rintro p ⟨hp,hpz,hpu,hnd,hpj⟩ hallow
    have hd := huQ p hp hpu
    have ha : x ≡ centerShift D t [MOD p] := by
      simpa only [prescribe,ite_eq_left (show z < p ∧ ¬p ∣ D ∧ avoids ex p (centerShift D t)
        from ⟨hpz,hnd,hallow⟩)] using (hx.of_dvd hd).trans (hb p hp hd (Or.inr hpj))
    have hh : s + centerShift D t ≡ 0 + centerShift D t [MOD p] := by
      rw [he,add_comm 0]; exact ha.add hpj.modEq_zero_nat
    exact hp.coprime_iff_not_dvd.mp (hs.of_dvd_left hd)
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hh))

lemma congr_control {v : ℕ → ℕ} {t b x s j : ℕ} (hzu : z ≤ u)
    (huQ : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hb : ∀ p : ℕ, p.Prime → p ∣ Q → b ≡ prescribe D z ex v t p [MOD p])
    (hx : x ≡ b [MOD Q]) (hs : Q.Coprime s)
    (he : s + centerShift D t = x + j) : Possible D z u ex v j t :=
  congr_control_at hzu huQ (fun p hp hd _ => hb p hp hd) hx hs he

end Translation
end Goldbach
