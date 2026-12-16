import Goldbach.Local
import Mathlib.Tactic.Ring

/-! # Avoiding the roots of a finite list of affine forms -/
namespace Goldbach.Power
open Finset
variable {ι : Type} {p : ℕ} {x y : ℤ}

lemma prime_product (hp : p.Prime) (h : (p:ℤ) ∣ x*y) : (p:ℤ) ∣ x ∨ (p:ℤ) ∣ y := by
  simpa only [Int.natCast_dvd,Int.natAbs_mul,hp.dvd_mul] using h

lemma avoid_at (F : Finset ι) (A B : ι → ℤ) (hp : p.Prime) (hc : F.card < p)
    (h : ∀ i ∈ F, (p:ℤ) ∣ A i → ¬(p:ℤ) ∣ B i) :
    ∃ t : ℕ, ∀ i ∈ F, ¬(p:ℤ) ∣ A i * t + B i := by
  classical
  by_contra! hn
  choose f hf hd using hn
  obtain ⟨s,hs,t,ht,hst,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show F.card < (range p).card by rwa [card_range]) (f:=f) (fun i _ => hf i)
  have h₁ := hd s
  rw [he] at h₁
  have h₂ := hd t
  have h₃ : (p:ℤ) ∣ A (f t) * (t-s:ℤ) := by
    rw [mul_sub,←add_sub_add_right_eq_sub _ _ (B (f t))]
    exact dvd_sub h₂ h₁
  rcases prime_product hp h₃ with ha|ha
  · exact h _ (hf t) ha ((dvd_add_right (dvd_mul_of_dvd_left ha (t:ℤ))).mp h₂)
  exact hst ((Nat.modEq_iff_dvd.mpr ha).eq_of_lt_of_lt (mem_range.mp hs) (mem_range.mp ht))

/-- A single arithmetic progression works simultaneously at every listed prime. -/
lemma avoid_progression (F : Finset ι) (A B : ι → ℤ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ F.card < p ∧ ∀ i ∈ F, (p:ℤ) ∣ A i → ¬(p:ℤ) ∣ B i) :
    ∃ a d : ℕ, 0 < d ∧ ∀ t : ℕ, ∀ p ∈ S, ∀ i ∈ F,
      ¬(p:ℤ) ∣ A i * (↑(a+d*t : ℕ)) + B i := by
  classical
  have step (p : ℕ) : ∃ t : ℕ, p ∈ S → ∀ i ∈ F, ¬(p:ℤ) ∣ A i * t + B i := by
    by_cases hp : p ∈ S
    · obtain ⟨h₁,h₂,h₃⟩ := hs p hp
      obtain ⟨t,ht⟩ := avoid_at F A B h₁ h₂ h₃
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose v hv using step
  let d := ∏ p ∈ S, p
  have hpos : 0 < d := prod_pos (fun p hp => (hs p hp).1.pos)
  obtain ⟨a,ha⟩ := crt_powers d hpos.ne' v
  refine ⟨a,d,hpos,?_⟩
  intro t p hp i hi
  have hd : p ∣ d := dvd_prod_of_mem _ hp
  have hh := ha p 1 (hs p hp).1 (by rwa [pow_one])
  rw [pow_one] at hh
  have hm : a + d*t ≡ v p [MOD p] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hd t)).trans hh
  exact fun h => hv p hp i hi ((((Int.natCast_modEq_iff.mpr hm).mul_left
    (A i)).add_right (B i)).dvd_iff.mp h)

end Goldbach.Power
