import Analytic.Triple.Lines
import Goldbach.Power.Local

/-! # The three distinguished endpoints in Corollary 26 -/
namespace Goldbach.Power
open Finset Triple
noncomputable section

def Congruences (b g p q r : ℕ) :=
  g^b ∣ p-1 ∧ g^b ∣ q+g-1 ∧ g^b ∣ r-1 ∧ allOne g p q r

def First (b : ℕ) (E : Finset Route) (x : ℕ) :=
  ∀ e ∈ E, x+e.u ≡ 1 [MOD e.g^b]

def Second (b : ℕ) (E : Finset Route) (y : ℕ) :=
  ∀ e ∈ E, y ≡ e.z+e.u+1 [MOD e.g^b]

variable {X R M : ℝ} {N b A v n x y w g p q r : ℕ} {E : Finset Route}
  {e : Route} {L P Q : Line}

lemma positive_signs (hn : 2 ≤ N) (h : N ≡ 3 [MOD g]) (hq : q ≡ 1 [MOD g]) :
    Signs N g q := by
  have he : N-2 ≡ 1 [MOD g] := by
    apply Nat.ModEq.add_left_cancel' 2
    rw [Nat.add_sub_of_le hn]
    exact h
  intro t a ht hd
  refine ⟨fun _ => hq.of_dvd hd,?_⟩
  intro hh
  by_cases ha : a = 0
  · simp [ha]
  exact (ht.not_dvd_one (((he.of_dvd ((dvd_pow_self _ ha).trans hd)).dvd_iff dvd_rfl).mp hh)).elim

lemma congruences (H : SixPrimes X R N g p q r) (hb : 0 < b)
    (hn : N ≡ 3 [MOD g^b]) (hp : p ≡ 1 [MOD g^b]) (hq : q+g ≡ 1 [MOD g^b]) :
    Congruences b g p q r := by
  have hr : r ≡ 1 [MOD g^b] := by
    apply Nat.ModEq.add_left_cancel' (1+1)
    exact (((hp.add hq).symm.add_right r).trans (by rw [←H.second]; exact hn))
  exact ⟨hp.symm.dvd',hq.symm.dvd',hr.symm.dvd',H.all_one (hn.of_dvd (dvd_pow_self _ hb.ne'))⟩

theorem assemble (H : Tracks X N A v L P Q (First b E) (Second b E))
    (hb : 0 < b) (hn : 2 ≤ N) (he : e ∈ E) (hn' : N ≡ 3 [MOD e.g^b])
    (h₁ : e.u+e.g ≤ A) (h₂ : e.z+e.u+e.g ≤ A) (h₃ : e.z+e.g ≤ A)
    (hs : x+y+w = 11*v)
    (hx : Hit L .first (e.u,e.u+e.g) v R x)
    (hy : Hit P .second (e.z+e.u,e.z+e.u+e.g) v R y)
    (hw : Hit Q .first (e.z,e.z+e.g) v R w) :
    let p := L.val x+e.u
    let q := P.val y-(e.z+e.u+e.g)
    let r := Q.val w+e.z
    SixPrimes X R N e.g p q r ∧ Congruences b e.g p q r := by
  let q := P.val y-(e.z+e.u+e.g)
  have hp := H.first x e he
  have hq : q+e.g ≡ 1 [MOD e.g^b] := by
    apply Nat.ModEq.add_left_cancel' (e.z+e.u)
    have := h₂.trans (H.middle.floor H.pos y)
    rw [show e.z+e.u+(q+e.g) = P.val y by unfold q; omega]
    exact H.second y e he
  have hd : e.g ∣ e.g^b := dvd_pow_self _ hb.ne'
  have hg := positive_signs hn (hn'.of_dvd hd) (Nat.add_modulus_modEq_iff.mp (hq.of_dvd hd))
  have hleft : Pair (L.val x+e.u) e.g R := by
    simpa only [marks,Side.base,width,Nat.add_sub_cancel_left] using hx.2
  have hmid : Pair q e.g R := by
    simpa only [q,marks,Side.base,width,Nat.add_sub_cancel_left] using hy.2
  have hright : Pair (Q.val w+e.z) e.g R := by
    simpa only [marks,Side.base,width,Nat.add_sub_cancel_left] using hw.2
  have six := H.finish h₁ h₂ h₃ rfl hs hx.1 hy.1 hw.1 hleft hmid hright (hp.of_dvd hd) hg
  exact ⟨six,congruences six hb hn' hp hq⟩

theorem triples (H : Tracks X N A v L P Q (First b E) (Second b E))
    (hb : 0 < b) (hn : 2 ≤ N) (he : e ∈ E) (hn' : N ≡ 3 [MOD e.g^b])
    (h₁ : e.u+e.g ≤ A) (h₂ : e.z+e.u+e.g ≤ A) (h₃ : e.z+e.g ≤ A)
    (h : AlignedStarts L P Q v 1 e.u (e.u+e.g) e.z M R) :
    Triples X R M N e.g (Congruences b e.g) := by
  simp only [AlignedStarts,one_mul,Nat.add_sub_cancel_left,←add_assoc] at h
  apply h.map (fun x => L.val x+e.u) _
    (fun _ _ _ _ h => L.mono.injective (Nat.add_right_cancel h))
  intro x hx
  apply hx.2.map (fun y => (P.val y-(e.z+e.u+e.g),Q.val (11*v-x-y)+e.z))
  · rintro y ⟨hy,w,hs,hw⟩
    rw [show 11*v-x-y = w by omega]
    exact assemble H hb hn he hn' h₁ h₂ h₃ hs hx.1 hy hw
  intro a b _ _ eq
  have ha' := h₂.trans (H.middle.floor H.pos a)
  have hb' := h₂.trans (H.middle.floor H.pos b)
  have heq : P.val a-(e.z+e.u+e.g) = P.val b-(e.z+e.u+e.g) := congrArg Prod.fst eq
  exact P.mono.injective (by omega)

end
end Goldbach.Power
