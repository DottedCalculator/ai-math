import Goldbach.Triple.Classes
import Goldbach.Translation

/-! # Local residue choices for x+y+w=N -/
namespace Goldbach.Triple
open Finset Translation
noncomputable section

structure Safe (S : Finset ℕ) (p a b c : ℕ) : Prop where
  left : ∀ i ∈ S, ¬p ∣ a+i
  middle : ∀ i ∈ S, ¬b ≡ i [MOD p]
  right : ∀ i ∈ S, ¬p ∣ c+i

structure Plan (N A q z : ℕ) (S : Finset ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  fixed₁ : ∀ p, p ∣ A → a p = 1
  fixed₂ : ∀ p, p ∣ A → b p = z
  safe : ∀ p, p.Prime → p ∣ q → Safe S p (a p) (b p) (c p)
  sum : ∀ p, p.Prime → p ∣ q → a p + b p + c p ≡ N [MOD p]

def Follows (q : ℕ) (f : ℕ → ℕ) (a : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ q → a ≡ f p [MOD p]

variable {S : Finset ℕ} {A N p q z J : ℕ}

lemma safe_large (hp : p.Prime) (hbig : 2*S.card < p) (N : ℕ) :
    ∃ a b : ℕ, Safe S p a b (minusMod p N (a+b)) := by
  obtain ⟨a,ha⟩ := fill (show S.card < p by omega)
    (show (leftEx S p).card ≤ S.card from card_image_le)
  let ban := fun m => S ∪ S.image (fun i => minusMod m (N+i) a)
  have hban : (ban p).card ≤ 2*S.card :=
    (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
  obtain ⟨b,hb⟩ := fill hbig (ex:=ban) hban
  refine ⟨a,b,?_,fun i hi => hb i (mem_union_left _ hi),?_⟩
  · intro i hi hd
    exact ha _ (mem_image_of_mem (minusMod p 0) hi)
      (Nat.ModEq.add_right_cancel' i (hd.modEq_zero_nat.trans (minusMod_spec hp.pos 0 i).symm))
  intro i hi hd
  apply hb _ (mem_union_right S (mem_image_of_mem (fun i => minusMod p (N+i) a) hi))
  apply Nat.ModEq.add_right_cancel' a
  apply Nat.ModEq.trans _ (minusMod_spec hp.pos (N+i) a).symm
  have he := (minusMod_spec hp.pos N (a+b)).add_right i
  rw [show minusMod p N (a+b)+(a+b)+i = (minusMod p N (a+b)+i)+(b+a) by omega] at he
  exact ((Nat.add_modEq_right_iff.mpr hd).symm.trans he)

lemma safe_small (hp : p.Prime) (hd : p ∣ A)
    (hcommon : ∀ i ∈ S, p ∣ i) (hc : Compatible A N z) :
    Safe S p 1 z (minusMod p N (1+z)) := by
  refine ⟨fun i hi h => hp.not_dvd_one ((Nat.dvd_add_iff_left (hcommon i hi)).mpr h),?_,?_⟩
  · intro i hi he
    exact hp.coprime_iff_not_dvd.mp (hc.unit.of_dvd_left hd)
      ((he.dvd_iff dvd_rfl).mpr (hcommon i hi))
  intro i hi h
  have hv := (Nat.dvd_add_iff_left (hcommon i hi)).mpr h
  exact hc.avoid p hp hd ((minusMod_spec hp.pos N (1+z)).symm.trans
    (Nat.add_modEq_right_iff.mpr hv))

lemma plan (hA : 0 < A) (hn : 2 ≤ N) (ho : Odd N)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2*S.card → p ∣ A)
    (hcommon : ∀ p : ℕ, p.Prime → p ∣ A → ∀ i ∈ S, p ∣ i) (q : ℕ) :
    ∃ z, Signs N A z ∧ Nonempty (Plan N A q z S) := by
  classical
  obtain ⟨z,hz⟩ := signed_class A N hA
  have hc := hz.compatible hn ho
  have h : ∀ p : ℕ, ∃ a b : ℕ, (p ∣ A → a = 1 ∧ b = z) ∧
      (p.Prime → Safe S p a b (minusMod p N (a+b))) := by
    intro p
    by_cases ha : p ∣ A
    · exact ⟨1,z,fun _ => ⟨rfl,rfl⟩,fun hp => safe_small hp ha (hcommon p hp ha) hc⟩
    by_cases hp : p.Prime
    · obtain ⟨a,b,he⟩ := safe_large hp (lt_of_not_ge (fun h => ha (hsmall p hp h))) N
      exact ⟨a,b,fun hd => (ha hd).elim,fun _ => he⟩
    exact ⟨0,0,fun hd => (ha hd).elim,fun h => (hp h).elim⟩
  choose a b hab using h
  refine ⟨z,hz,⟨⟨a,b,fun p => minusMod p N (a p+b p),
    fun p hd => ((hab p).1 hd).1,fun p hd => ((hab p).1 hd).2,
    fun p hp _ => (hab p).2 hp,?_⟩⟩⟩
  intro p hp _
  rw [add_comm (a p + b p)]
  exact minusMod_spec hp.pos _ _

theorem Plan.classes (P : Plan N A q z S) (hq : 0 < q) (hd : A ∣ q) (hz : Signs N A z)
    (h₁ : ∀ a, Follows q P.a a → Sparse A q a J)
    (h₂ : ∀ b, Follows q P.b b → Sparse A q b J)
    (h₃ : ∀ c, Follows q P.c c → Sparse A q c J) :
    Classes N A q J S := by
  obtain ⟨a,ha,ha'⟩ := recover hq.ne' hd P.fixed₁
  obtain ⟨b,hb,hb'⟩ := recover hq.ne' hd P.fixed₂
  let c := minusMod q N (a+b)
  have h : a+b+c ≡ N [MOD q] := by rw [add_comm]; exact minusMod_spec hq _ _
  have hc : Follows q P.c c := by
    intro p hp hm
    apply Nat.ModEq.add_left_cancel' (a+b)
    exact ((h.of_dvd hm).trans (P.sum _ hp hm).symm).trans
      (((ha' p hp hm).add (hb' p hp hm)).add_right _).symm
  refine ⟨a,b,c,h,ha,hz.transfer hb,⟨h₁ a ha',?_⟩,⟨h₂ b hb',?_⟩,⟨h₃ c hc,?_⟩⟩
  · intro p hp hm i hi h
    exact (P.safe p hp hm).left i hi (((ha' p hp hm).add_right i).dvd_iff dvd_rfl |>.mp h)
  · intro p hp hm i hi h
    exact (P.safe p hp hm).middle i hi ((hb' p hp hm).symm.trans h)
  intro p hp hm i hi h
  exact (P.safe p hp hm).right i hi (((hc p hp hm).add_right i).dvd_iff dvd_rfl |>.mp h)

end
end Goldbach.Triple
