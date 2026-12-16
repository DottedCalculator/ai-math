import Analytic.Triple.Extract
import Goldbach.Triple.Statement

/-! # Recover the integer identities, congruences and distinctness of all six endpoints -/
namespace Goldbach.Triple
open Finset
noncomputable section

structure Tracks (X : ℝ) (N A v : ℕ) (L P Q : Line)
    (firstClass : ℕ → Prop := fun x => x ≡ 1 [MOD A])
    (secondClass : ℕ → Prop := Signs N A) : Prop where
  pos : 0 < X
  left : Domain X A v L
  middle : Domain X A v P
  right : Domain X A v Q
  first : ∀ x, firstClass (L.val x)
  second : ∀ y, secondClass (P.val y)
  span₁ : L.val (8*v)+2*A < P.A
  span₂ : P.val (8*v)+2*A < Q.A
  equation : ∀ x y w, x+y+w = 11*v → L.val x + P.val y + Q.val w = N

variable {X R M : ℝ} {N A v i j z d K x y w : ℕ} {L P Q : Line}

lemma Domain.range (H : Domain X A v L) (hx : x ∈ Ioc 0 (8*v)) :
    X/5 + 2*A ≤ L.val x ∧ (L.val x:ℝ) + 2*A ≤ X := by
  have h₁ : L.A ≤ L.val x := Nat.le_add_right ..
  have h₂ := L.mono.monotone (mem_Ioc.mp hx).2
  exact ⟨H.low.trans (Nat.cast_le.mpr h₁),
    (add_le_add (Nat.cast_le.mpr h₂) le_rfl).trans H.high⟩

lemma Domain.floor (H : Domain X A v L) (hX : 0 < X) (x : ℕ) : A ≤ L.val x := by
  have hh : (A:ℝ) ≤ L.A := by linarith [H.low,Nat.cast_nonneg (α:=ℝ) A]
  exact (Nat.cast_le.mp hh).trans (Nat.le_add_right ..)

lemma endpoints {a g : ℕ} (hx : 0 < X) (H : Domain X A v L) (ht : x ∈ Ioc 0 (8*v))
    (ha : L.val x ≤ a+A) (hb : a+g ≤ L.val x+A) {p : ℕ} (h : p = a ∨ p = a+g) :
    X/10 < p ∧ (p:ℝ) ≤ X := by
  obtain ⟨hl,hu⟩ := H.range ht
  have he : (L.val x:ℝ) ≤ (a:ℝ)+A := by exact_mod_cast ha
  have he' : (a:ℝ)+g ≤ (L.val x:ℝ)+A := by exact_mod_cast hb
  rcases h with rfl|rfl <;> push_cast <;> constructor <;>
    linarith [Nat.cast_nonneg (α:=ℝ) A,Nat.cast_nonneg (α:=ℝ) g]

lemma distinct {p q r g : ℕ} (hg : 0 < g) (h₁ : p+g < q) (h₂ : q+g < r) :
    [p,p+g,q,q+g,r,r+g].Nodup := by
  simp [List.nodup_cons]; omega

lemma Alignment.scaled (ha : Alignment K i j z) (hk : d*K ≤ A) :
    let g := d*(j-i)
    d*i+g = d*j ∧ d*(z+i)+g = d*(z+j) ∧ d*z+g = d*(z+(j-i)) ∧
      d*j ≤ A ∧ d*(z+j) ≤ A ∧ d*(z+(j-i)) ≤ A ∧
      g ∣ d*i ∧ g ∣ d*(z+j) := by
  have he : j = i+(j-i) := (Nat.add_sub_cancel' ha.lt.le).symm
  have hdiv : j-i ∣ j := by
    have h := dvd_add ha.first_divides (dvd_refl (j-i))
    rwa [←he] at h
  exact ⟨by rw [←Nat.mul_add,←he],by rw [←Nat.mul_add,add_assoc,←he],(Nat.mul_add _ _ _).symm,
    (Nat.mul_le_mul_left _ ha.upper).trans hk,(Nat.mul_le_mul_left _ ha.middle).trans hk,
    (Nat.mul_le_mul_left _ ha.last).trans hk,mul_dvd_mul_left _ ha.first_divides,
    mul_dvd_mul_left _ (dvd_add ha.last_divides hdiv)⟩

theorem Tracks.finish {firstClass secondClass : ℕ → Prop}
    (H : Tracks X N A v L P Q firstClass secondClass) {u j z g : ℕ}
    (h₁ : u+g ≤ A) (h₂ : j ≤ A) (h₃ : z+g ≤ A) (h₄ : j = z+u+g)
    (he : x+y+w = 11*v) (hx : x ∈ Ioc 0 (8*v)) (hy : y ∈ Ioc 0 (8*v)) (hw : w ∈ Ioc 0 (8*v))
    (hleft : Pair (L.val x + u) g R) (hmid : Pair (P.val y - j) g R)
    (hright : Pair (Q.val w + z) g R) (hp : L.val x + u ≡ 1 [MOD g])
    (hsg : Signs N g (P.val y-j)) :
    SixPrimes X R N g (L.val x+u) (P.val y-j) (Q.val w+z) := by
  have hY := h₂.trans (H.middle.floor H.pos y)
  have he₀ := H.equation x y w he
  have hX := L.mono.monotone (mem_Ioc.mp hx).2
  have hy' := P.mono.monotone (mem_Ioc.mp hy).2
  have hP : P.A ≤ P.val y := Nat.le_add_right ..
  have hQ : Q.A ≤ Q.val w := Nat.le_add_right ..
  have he₁ := H.span₁
  have he₂ := H.span₂
  refine ⟨by omega,by omega,by omega,hleft,hmid,hright,
    distinct hleft.gap.pos (by omega) (by omega),?_,
    (symmetric_iff_modEq hleft.gap.left.one_le).mpr hp,hsg,hsg.square⟩
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h|h|h|h|h|h
  · exact endpoints (a:=L.val x+u) (g:=g) H.pos H.left hx (by omega) (by omega) (.inl h)
  · exact endpoints (a:=L.val x+u) (g:=g) H.pos H.left hx (by omega) (by omega) (.inr h)
  · exact endpoints (a:=P.val y-j) (g:=g) H.pos H.middle hy (by omega) (by omega) (.inl h)
  · exact endpoints (a:=P.val y-j) (g:=g) H.pos H.middle hy (by omega) (by omega) (.inr h)
  · exact endpoints (a:=Q.val w+z) (g:=g) H.pos H.right hw (by omega) (by omega) (.inl h)
  exact endpoints (a:=Q.val w+z) (g:=g) H.pos H.right hw (by omega) (by omega) (.inr h)

theorem Tracks.assemble (H : Tracks X N A v L P Q) (ha : Alignment K i j z)
    (hk : d*K ≤ A) (hg : d*(j-i) ∣ A) (he : x+y+w = 11*v)
    (hx : Hit L .first (d*i,d*j) v R x)
    (hy : Hit P .second (d*(z+i),d*(z+j)) v R y)
    (hw : Hit Q .first (d*z,d*(z+(j-i))) v R w) :
    SixPrimes X R N (d*(j-i)) (L.val x+d*i) (P.val y-d*(z+j)) (Q.val w+d*z) := by
  let g := d*(j-i)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := ha.scaled hk
  have hY := h₅.trans (H.middle.floor H.pos y)
  have hleft : Pair (L.val x + d*i) g R := by
    have hh := hx.2
    simp only [marks,Side.base,width,←Nat.mul_sub] at hh
    exact hh
  have hmid : Pair (P.val y - d*(z+j)) g R := by
    have hh := hy.2
    simp only [marks,Side.base,width,←Nat.mul_sub,Nat.add_sub_add_left] at hh
    exact hh
  have hright : Pair (Q.val w + d*z) g R := by
    have hh := hw.2
    simp only [marks,Side.base,width,←Nat.mul_sub,Nat.add_sub_cancel_left] at hh
    exact hh
  have hp : L.val x+d*i ≡ 1 [MOD g] :=
    (Nat.add_modEq_left_iff.mpr h₇).trans ((H.first x).of_dvd hg)
  have he' : P.val y-d*(z+j) ≡ P.val y [MOD g] := by
    have hh : P.val y - d*(z+j) + d*(z+j) ≡ P.val y - d*(z+j) [MOD g] :=
      Nat.add_modEq_left_iff.mpr h₈
    rw [Nat.sub_add_cancel hY] at hh
    exact hh.symm
  have hsg := ((H.second y).of_dvd hg).transfer he'
  exact H.finish (u:=d*i) (j:=d*(z+j)) (z:=d*z) (g:=g)
    (by omega) h₅ (by omega) (by rw [Nat.mul_add]; omega)
    he hx.1 hy.1 hw.1 hleft hmid hright hp hsg

theorem Tracks.triples (H : Tracks X N A v L P Q) (ha : Alignment K i j z)
    (hk : d*K ≤ A) (hg : d*(j-i) ∣ A) (h : AlignedStarts L P Q v d i j z M R) :
    Triples X R M N (d*(j-i)) (fun _ _ _ => True) := by
  apply h.map (fun x => L.val x+d*i) _
    (fun _ _ _ _ h => L.mono.injective (Nat.add_right_cancel h))
  intro x hx
  have hY := (ha.scaled hk).2.2.2.2.1
  apply hx.2.map (fun y => (P.val y-d*(z+j),Q.val (11*v-x-y)+d*z))
  · rintro y ⟨hy,w,he,hw⟩
    rw [show 11*v-x-y = w by omega]
    exact ⟨H.assemble ha hk hg he hx.1 hy hw,trivial⟩
  intro a b _ _ he
  have ha' := hY.trans (H.middle.floor H.pos a)
  have hb' := hY.trans (H.middle.floor H.pos b)
  have heq : P.val a-d*(z+j) = P.val b-d*(z+j) := congrArg Prod.fst he
  exact P.mono.injective (by omega)

end
end Goldbach.Triple
