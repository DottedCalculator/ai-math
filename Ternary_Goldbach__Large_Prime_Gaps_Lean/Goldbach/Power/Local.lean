import Goldbach.Power.Grid
import Goldbach.Triple.Residues

/-! # Residue classes for all candidate lengths at once -/
namespace Goldbach.Power
open Finset Triple Translation
noncomputable section
open Classical

def Lock (b : ℕ) (E : Finset Route) (x y : ℕ) :=
  ∀ e ∈ E, x + e.u ≡ 1 [MOD e.g^b] ∧ y ≡ e.z+e.u+1 [MOD e.g^b]

def AtPrime (p b Q : ℕ) (E : Finset Route) (x y : ℕ) :=
  ∀ e ∈ E, ∀ a : ℕ, p^a ∣ e.g^b → p^a ∣ Q →
    x + e.u ≡ 1 [MOD p^a] ∧ y ≡ e.z+e.u+1 [MOD p^a]

structure Local (N b Q : ℕ) (S : Finset ℕ) (E : Finset Route) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  z : ℕ → ℕ
  fixed : ∀ p : ℕ, p.Prime → p ∣ Q → AtPrime p b Q E (x p) (y p)
  safe : ∀ p : ℕ, p.Prime → p ∣ Q → Safe S p (x p) (y p) (z p)
  sum : ∀ p : ℕ, p.Prime → p ∣ Q → x p+y p+z p ≡ N [MOD p]

def Accepted (N b A Q J : ℕ) (S : Finset ℕ) (E : Finset Route) :=
  ∃ x y z, x+y+z ≡ N [MOD Q] ∧ Lock b E x y ∧
    Admitted .first A Q J S x ∧ Admitted .second A Q J S y ∧ Admitted .first A Q J S z

variable {p a k G N b A Q J : ℕ} {S : Finset ℕ} {E : Finset Route}

lemma prime_mod {x y D : ℕ} (h : ∀ p a : ℕ, p.Prime → p^a ∣ D → x ≡ y [MOD p^a]) :
    x ≡ y [MOD D] := by
  rcases le_total x y with hxy|hxy
  · rw [Nat.modEq_iff_dvd' hxy,Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p a hp hd => (h p a hp hd).dvd'
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' hxy,Nat.dvd_iff_prime_pow_dvd_dvd]
  exact fun p a hp hd => (h p a hp hd).symm.dvd'

lemma at_prime (H : Grid k b G S E) (hp : p.Prime) (hq : 0 < Q) (hd : p ∣ Q)
    (hn : N ≡ 3 [MOD p]) :
    ∃ x y z, AtPrime p b Q E x y ∧ Safe S p x y z ∧ x+y+z ≡ N [MOD p] := by
  by_cases hg : p ∣ G
  · have hm (i : ℕ) (hi : i ∈ S) : p ∣ i := hg.trans (H.common i hi)
    have h (i : ℕ) (hi : i ∈ S) : ¬p ∣ 1+i :=
      fun h => hp.not_dvd_one ((Nat.dvd_add_iff_left (hm i hi)).mpr h)
    refine ⟨1,1,1,?_,⟨h,fun i hi he => hp.not_dvd_one
      ((he.dvd_iff dvd_rfl).mpr (hm i hi)),h⟩,hn.symm⟩
    intro e he a hpow _
    obtain ⟨hu,hz⟩ := H.deep p a hp hg e he hpow
    exact ⟨Nat.add_modEq_left_iff.mpr hu,(Nat.add_modEq_right_iff.mpr (dvd_add hz hu)).symm⟩
  by_cases ha : ∃ e ∈ E, p ∣ e.g
  · obtain ⟨e,he,hg'⟩ := ha
    obtain ⟨_,hu,_,hz,_,hzu,_⟩ := H.positions e he
    let x := minusMod Q 1 e.u
    let z := minusMod Q 1 e.z
    have hx : x + e.u ≡ 1 [MOD Q] := minusMod_spec hq _ _
    have hz' : z + e.z ≡ 1 [MOD Q] := minusMod_spec hq _ _
    have safe (i : ℕ) (hi : i ∈ S) (y : ℕ) (hy : y+i ≡ 1 [MOD Q]) (w : ℕ) (hw : w ∈ S) :
        ¬p ∣ y+w := by
      intro hh
      apply H.safe p hp hg e he hg' w hw i hi
      rw [add_comm w]
      have h := ((hy.of_dvd hd).symm.add_right w)
      rw [show y+i+w = y+w+i by omega] at h
      exact h.trans (Nat.add_modEq_right_iff.mpr hh)
    refine ⟨x,e.z+e.u+1,z,?_,⟨safe _ hu x hx,fun i hi => H.safe p hp hg e he hg'
      _ hzu i hi,safe _ hz z hz'⟩,?_⟩
    · intro r hr a hpw hd'
      by_cases h : a = 0
      · simp only [h,pow_zero]; exact ⟨Nat.modEq_one,Nat.modEq_one⟩
      have hpr := hp.dvd_of_dvd_pow ((dvd_pow_self _ h).trans hpw)
      rw [←H.unique p hp hg e he hg' r hr hpr]
      exact ⟨hx.of_dvd hd',.rfl⟩
    rw [show x+(e.z+e.u+1)+z = x+e.u+(z+e.z)+1 by omega]
    exact ((((hx.add hz').add_right 1).of_dvd hd).trans hn.symm)
  obtain ⟨x,y,hs⟩ := safe_large hp
    (lt_of_not_ge (fun h => hg (H.small p hp h))) N
  refine ⟨x,y,_,?_,hs,by rw [add_comm]; exact minusMod_spec hp.pos _ _⟩
  intro e he a hpow _
  by_cases h : a = 0
  · simp only [h,pow_zero]; exact ⟨Nat.modEq_one,Nat.modEq_one⟩
  exact (ha ⟨e,he,hp.dvd_of_dvd_pow ((dvd_pow_self _ h).trans hpow)⟩).elim

lemma local_exists (H : Grid k b G S E) (hq : 0 < Q)
    (hn : ∀ p : ℕ, p.Prime → p ∣ Q → N ≡ 3 [MOD p]) : Nonempty (Local N b Q S E) := by
  have step (p : ℕ) : ∃ x y z, p.Prime → p ∣ Q →
      AtPrime p b Q E x y ∧ Safe S p x y z ∧ x+y+z ≡ N [MOD p] := by
    by_cases h : p.Prime ∧ p ∣ Q
    · obtain ⟨x,y,z,he⟩ := at_prime H h.1 hq h.2 (hn p h.1 h.2)
      exact ⟨x,y,z,fun _ _ => he⟩
    exact ⟨0,0,0,fun hp hd => (h ⟨hp,hd⟩).elim⟩
  choose x y z h using step
  exact ⟨⟨x,y,z,fun p hp hd => (h p hp hd).1,fun p hp hd => (h p hp hd).2.1,
    fun p hp hd => (h p hp hd).2.2⟩⟩

theorem Local.accept (P : Local N b Q S E) (hq : 0 < Q) (hd : ∀ e ∈ E, e.g^b ∣ Q)
    (h₁ : ∀ x, Follows Q P.x x → Sparse A Q x J)
    (h₂ : ∀ y, Follows Q P.y y → Sparse A Q y J)
    (h₃ : ∀ z, Follows Q P.z z → Sparse A Q z J) : Accepted N b A Q J S E := by
  obtain ⟨x,hx⟩ := crt_powers Q hq.ne' P.x
  obtain ⟨y,hy⟩ := crt_powers Q hq.ne' P.y
  have hx' : Follows Q P.x x := fun p hp hm => by simpa using hx p 1 hp (by simpa)
  have hy' : Follows Q P.y y := fun p hp hm => by simpa using hy p 1 hp (by simpa)
  let z := minusMod Q N (x+y)
  have he : x+y+z ≡ N [MOD Q] := by rw [add_comm]; exact minusMod_spec hq _ _
  have hz' : Follows Q P.z z := by
    intro p hp hm
    apply Nat.ModEq.add_left_cancel' (x+y)
    exact ((he.of_dvd hm).trans (P.sum _ hp hm).symm).trans
      (((hx' p hp hm).add (hy' p hp hm)).add_right _).symm
  refine ⟨x,y,z,he,?_,⟨h₁ x hx',?_⟩,⟨h₂ y hy',?_⟩,⟨h₃ z hz',?_⟩⟩
  · intro e he'
    have step (p a : ℕ) (hp : p.Prime) (h : p^a ∣ e.g^b) :
        x + e.u ≡ 1 [MOD p^a] ∧ y ≡ e.z+e.u+1 [MOD p^a] := by
      by_cases h₀ : a = 0
      · simp only [h₀,pow_zero]; exact ⟨Nat.modEq_one,Nat.modEq_one⟩
      have hq' := h.trans (hd e he')
      obtain ⟨hu,hv⟩ := P.fixed p hp ((dvd_pow_self _ h₀).trans hq') e he' a h hq'
      exact ⟨((hx p a hp hq').add_right _).trans hu,(hy p a hp hq').trans hv⟩
    exact ⟨prime_mod (fun _ _ hp h => (step _ _ hp h).1),
      prime_mod (fun _ _ hp h => (step _ _ hp h).2)⟩
  · intro p hp hm i hi h
    exact (P.safe p hp hm).left i hi (((hx' p hp hm).add_right i).dvd_iff dvd_rfl |>.mp h)
  · intro p hp hm i hi h
    exact (P.safe p hp hm).middle i hi ((hy' p hp hm).symm.trans h)
  intro p hp hm i hi h
  exact (P.safe p hp hm).right i hi (((hz' p hp hm).add_right i).dvd_iff dvd_rfl |>.mp h)

end
end Goldbach.Power
