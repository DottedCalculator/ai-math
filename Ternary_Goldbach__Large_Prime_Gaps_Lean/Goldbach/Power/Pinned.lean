import Goldbach.Power.Local
import Goldbach.Triple.ThreeWindows
import Goldbach.Exceptional

/-! # Reserving the primes of the gap moduli during translation

At a prime dividing R retain the original prescription. A new survivor
must then have a translated index divisible by a prime of R above z.
-/
namespace Goldbach.Power
open Finset Translation Triple
noncomputable section
open Classical

def keep (R z : ℕ) (f g : ℕ → ℕ) (p : ℕ) := if z < p ∧ p ∣ R then f p else g p

variable {A D R z u Q b J K N k : ℕ} {S : Finset ℕ} {E : Finset Route}
  {f g : ℕ → ℕ} {B : ℝ}

lemma outside {j : ℕ} (hr : 0 < R) (hj : j ∈ Icc 1 (6*D))
    (hn : j ∉ pinned (6*D) R z) (hb : Follows Q (keep R z f g) b)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ Q) (hpj : p ≤ z ∨ p ∣ j) : b ≡ g p [MOD p] := by
  have h : ¬(z < p ∧ p ∣ R) := by
    rintro ⟨hz,hd'⟩
    have hm := hpj.resolve_left hz.not_ge
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have he := Nat.div_mul_cancel hm
    exact hn (mem_biUnion.mpr ⟨p,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd',hr.ne'⟩,hz⟩,
      mem_image.mpr ⟨j/p,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hm) hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mpr (he.trans_le hu)⟩,he⟩⟩)
  simpa only [keep,ite_eq_right h] using hb p hp hd

lemma left_sparse (hza : z ≤ A) (hzu : z ≤ u) {t : ℕ} (ht : t < z)
    (hq : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q) (hr : 0 < R)
    (hb : Follows Q (keep R z f (prescribe (2*A) z (bans S) f t)) b)
    (hs : (survivors (2*A) z u (bans S) f t).card ≤ J) :
    Sparse A Q b (J + (pinned (6*(2*A)) R z).card) := by
  intro x hx he
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add_right hs _))
  apply card_le_card_of_injOn (fun s => s+centerShift (2*A) t-x)
  · intro s hh
    obtain ⟨hm,hc⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    let j := s+centerShift (2*A) t-x
    have heq : s+centerShift (2*A) t = x+j := by unfold j centerShift; omega
    have hj : j ∈ Icc 1 (6*(2*A)) := mem_Icc.mpr (by unfold j centerShift; omega)
    by_cases h : j ∈ pinned (6*(2*A)) R z
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨hj,
      congr_control_at hzu hq (outside hr hj h hb) he hc heq⟩)
  intro i hi j hj hij
  have h₁ := (mem_Icc.mp (mem_filter.mp hi).1).1
  have h₂ := (mem_Icc.mp (mem_filter.mp hj).1).1
  simp only [centerShift] at hij
  omega

lemma right_sparse (hza : z ≤ A) (hzu : z ≤ u) {t : ℕ} (ht : t < z)
    (hq : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q) (hr : 0 < R)
    (hb : Follows Q (keep R z f (reverseValues (2*A) z S f t)) b)
    (hs : (backwards (2*A) z u S f t).card ≤ J) :
    Sparse A Q b (J + (pinned (6*(2*A)) R z).card) := by
  intro x hx he
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add_right hs _))
  apply card_le_card_of_injOn (fun s => x+4*(2*A)+2*t-(s+1))
  · intro s hh
    obtain ⟨hm,hc⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    let j := x+4*(2*A)+2*t-(s+1)
    have heq : s+j+1 = x+4*(2*A)+2*t := by unfold j; omega
    have hj : j ∈ Icc 1 (6*(2*A)) := mem_Icc.mpr (by unfold j; omega)
    by_cases h : j ∈ pinned (6*(2*A)) R z
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨hj,
      backwards_control_at hzu hq (outside hr hj h hb) he hc heq⟩)
  intro i hi j hj hij
  have h₁ := (mem_Icc.mp (mem_filter.mp hi).1).2
  have h₂ := (mem_Icc.mp (mem_filter.mp hj).1).2
  dsimp at hij
  omega

def Local.shift (P : Local N b Q S E) (hr : ∀ e ∈ E, e.g^b ∣ R)
    (hz : 2 ≤ z) (hN : ∀ p : ℕ, p.Prime → p ∣ Q → N ≡ 3 [MOD p]) (D t : ℕ) :
    Local N b Q S E where
  x := keep R z P.x (prescribe D z (bans S) P.x t)
  y := keep R z P.y (prescribe D z (bans S) P.y t)
  z := keep R z P.z (reverseValues D z S P.z t)
  fixed := by
    intro p hp hm e he a h₁ h₂
    by_cases h : a = 0
    · simp only [h,pow_zero]; exact ⟨Nat.modEq_one,Nat.modEq_one⟩
    have hpr := ((dvd_pow_self _ h).trans h₁).trans (hr e he)
    by_cases hzp : z < p
    · simpa [keep,hpr,hzp] using P.fixed p hp hm e he a h₁ h₂
    simpa [keep,prescribe,hzp] using P.fixed p hp hm e he a h₁ h₂
  safe := by
    intro p hp hm
    by_cases h : z < p ∧ p ∣ R
    · simpa only [keep,ite_eq_left h] using P.safe p hp hm
    simp only [keep,ite_eq_right h]
    by_cases he : activeShift S D z t p <;> unfold activeShift at he
    · have hn : p ≠ 2 := by have := he.1; omega
      simpa only [prescribe,reverseValues,ite_eq_left he] using
        (trial hp hn he.2.2 : Safe S p _ _ _)
    simpa only [prescribe,reverseValues,ite_eq_right he] using P.safe p hp hm
  sum := by
    intro p hp hm
    by_cases h : z < p ∧ p ∣ R
    · simpa only [keep,ite_eq_left h] using P.sum p hp hm
    simp only [keep,ite_eq_right h]
    by_cases he : activeShift S D z t p <;> unfold activeShift at he
    · simp only [prescribe,reverseValues,ite_eq_left he]
      rw [add_comm]
      exact (minusMod_spec hp.pos _ _).trans (hN _ hp hm).symm
    simpa only [prescribe,reverseValues,ite_eq_right he] using P.sum p hp hm

theorem reserve (hz : 2 ≤ z) (hza : z ≤ A) (hzu : z ≤ u)
    (hQ : 0 < Q) (hr : 0 < R) (hd : R ∣ Q) (he : ∀ e ∈ E, e.g^b ∣ R)
    (hq : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hN : ∀ p : ℕ, p.Prime → p ∣ Q → N ≡ 3 [MOD p])
    (P : Local N b Q S E) (hB : 0 ≤ B) (hs : CutoffBound z B) (hsize : 3*S.card ≤ K)
    (hc : 4 * allowance (2*A) z u K B ≤ (J:ℝ)*z)
    (hc' : J + (pinned (6*(2*A)) R z).card ≤ k) : Accepted N b A Q k S E := by
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := simultaneous_shift (by omega : 0 < z) hB hs
    (fun p => (bans_size S p).trans hsize) hc P.x P.y P.z
  let P' := P.shift he hz hN (2*A) t
  exact P'.accept hQ (fun e h => (he e h).trans hd)
    (fun _ h x hx hh => (left_sparse hza hzu ht hq hr h h₁ x hx hh).trans hc')
    (fun _ h x hx hh => (left_sparse hza hzu ht hq hr h h₂ x hx hh).trans hc')
    (fun _ h x hx hh => (right_sparse hza hzu ht hq hr h h₃ x hx hh).trans hc')

end
end Goldbach.Power
