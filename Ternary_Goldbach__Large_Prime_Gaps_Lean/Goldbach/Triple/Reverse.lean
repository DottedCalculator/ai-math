import Goldbach.Triple.Translate

/-! # Counting the translated third window -/
namespace Goldbach.Triple
open Finset Translation
open scoped Classical
noncomputable section

def Back (D z u : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (j t : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ≤ z → p ≠ 2 →
    ¬t ≡ half p (minusMod p (j+1) (f p + 4*D)) [MOD p]) ∧
  (∀ p : ℕ, Free D z u j p → ¬avoids (bans S) p (centerShift D t))

def backwards (D z u : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  (Icc 1 (6*D)).filter (fun j => Back D z u S f j t)

def shiftsBack (D z u : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  (range z).filter (Back D z u S f j)

variable {D z u Q b x s j t K : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {B : ℝ}

lemma backwards_control_at (hzu : z ≤ u)
    (huQ : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hb : ∀ p : ℕ, p.Prime → p ∣ Q → (p ≤ z ∨ p ∣ j) →
      b ≡ reverseValues D z S f t p [MOD p])
    (hx : x ≡ b [MOD Q]) (hs : Q.Coprime s)
    (he : s+j+1 = x+4*D+2*t) : Back D z u S f j t := by
  constructor
  · intro p hp hz hn ht
    have hd := huQ p hp (hz.trans hzu)
    have hpx : x ≡ f p [MOD p] := by
      simpa [reverseValues,not_lt.mpr hz] using (hx.of_dvd hd).trans (hb p hp hd (Or.inl hz))
    have hm := (ht.add ht).trans (half_spec hp hn _)
    have hmp := ((hpx.add_right (4*D)).add hm)
    have hv : s+(j+1) ≡ 0+(j+1) [MOD p] := by
      rw [zero_add,←add_assoc,he,two_mul]
      apply hmp.trans
      rw [add_comm (f p + 4*D)]
      exact minusMod_spec hp.pos _ _
    exact hp.coprime_iff_not_dvd.mp (hs.of_dvd_left hd)
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hv))
  rintro p ⟨hp,hz,hpu,hnd,hpj⟩ hallow
  have hd := huQ p hp hpu
  let a := centerShift D t
  have hx' : x ≡ minusMod p 3 (a+a) [MOD p] := by
    simpa only [reverseValues,ite_eq_left (show z < p ∧ ¬p ∣ D ∧ avoids (bans S) p
      (centerShift D t) from ⟨hz,hnd,hallow⟩)] using (hx.of_dvd hd).trans (hb p hp hd (Or.inr hpj))
  have hmod := (hx'.add_right (a+a)).trans (minusMod_spec hp.pos 3 _)
  have heq : x+(a+a) = s+j+3 := by unfold a centerShift; omega
  rw [heq] at hmod
  have hzero : s+j ≡ 0 [MOD p] :=
    Nat.ModEq.add_right_cancel' 3 (by simpa only [zero_add] using hmod)
  have hs' : s ≡ 0 [MOD p] :=
    Nat.ModEq.add_right_cancel' j (hzero.trans (by simpa using hpj.modEq_zero_nat.symm))
  exact hp.coprime_iff_not_dvd.mp (hs.of_dvd_left hd) (Nat.modEq_zero_iff_dvd.mp hs')

lemma backwards_control (hzu : z ≤ u)
    (huQ : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hb : Follows Q (reverseValues D z S f t) b)
    (hx : x ≡ b [MOD Q]) (hs : Q.Coprime s)
    (he : s+j+1 = x+4*D+2*t) : Back D z u S f j t :=
  backwards_control_at hzu huQ (fun p hp hd _ => hb p hp hd) hx hs he

lemma odd_cutoff (h : CutoffBound z B) (T : Finset ℕ) (hT : T ⊆ range z)
    (r : ℕ → ℕ) (hr : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ≤ z → p ≠ 2 → ¬t ≡ r p [MOD p]) :
    (T.card:ℝ) ≤ 2*B := by
  have bound (U : Finset ℕ) (hU : U ⊆ T) (a : ℕ)
      (ha : ∀ t ∈ U, ¬t ≡ a [MOD 2]) : (U.card:ℝ) ≤ B := by
    apply h (fun p => if p=2 then a else r p) _ (hU.trans hT)
    intro t ht p hp hz
    by_cases he : p = 2
    · subst p
      simpa using ha t ht
    simpa [he] using hr t (hU ht) p hp hz he
  let P := fun t : ℕ => t ≡ 0 [MOD 2]
  have h₁ := bound (T.filter P) (filter_subset ..) 1 (by
    intro t ht h
    have h' : t ≡ 0 [MOD 2] := (mem_filter.mp ht).2
    exact (by decide : ¬ (0:ℕ) ≡ 1 [MOD 2]) (h'.symm.trans h))
  have h₂ := bound (T.filter (fun t => ¬P t)) (filter_subset ..) 0
    (fun _ ht => (mem_filter.mp ht).2)
  rw [←card_filter_add_card_filter_not (s:=T) P,Nat.cast_add]
  linarith

lemma reverse_viable (hs : CutoffBound z B)
    (hsize : ∀ p, (bans S p).card ≤ K) (hj : j ∈ Icc 1 (6*D)) :
    ((shiftsBack D z u S f j).card:ℝ) ≤
      (K:ℝ) + if j ∈ exceptional D z u then 2*B else 0 := by
  split
  · apply le_add_of_nonneg_of_le (Nat.cast_nonneg K)
    exact odd_cutoff hs _ (filter_subset ..)
      (fun p => half p (minusMod p (j+1) (f p + 4*D))) (fun _ h => (mem_filter.mp h).2.1)
  next hn =>
    rw [add_zero]
    have hh : ∃ p, Free D z u j p := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hj,h⟩)
    obtain ⟨p,hp⟩ := hh
    let T := shiftsBack D z u S f j
    have hinj : Set.InjOn (fun t => centerShift D t % p) T := by
      intro a ha b hb he
      have h' : a ≡ b [MOD p] := Nat.ModEq.add_left_cancel' (2*D+1) he
      exact h'.eq_of_lt_of_lt ((mem_range.mp (mem_filter.mp ha).1).trans hp.2.1)
        ((mem_range.mp (mem_filter.mp hb).1).trans hp.2.1)
    have hsub : Set.MapsTo (fun t => centerShift D t % p) T ((bans S p).image (· % p)) := by
      intro t ht
      have h := (mem_filter.mp ht).2.2 p hp
      by_contra h'
      exact h fun a ha he => h' (mem_image.mpr ⟨a,ha,he.symm⟩)
    exact_mod_cast (card_le_card_of_injOn _ hsub hinj).trans (card_image_le.trans (hsize p))

end
end Goldbach.Triple
