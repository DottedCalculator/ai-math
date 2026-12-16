import Goldbach.Template

/-!
# Assembling the reflected rows (§9)

The starts are x and y, the offsets are a < b, and the third prime is
N - x - y. The ranges used below contain the two short progressions in
§7 for large X. In particular the rows cannot collide with the third prime.
-/
namespace Goldbach
open Finset

variable {X R R' c B : ℝ} {d D x y N g p q z : ℕ} {S : Finset ℕ} {e : Edge}

def LeftBand (X : ℝ) (x : ℕ) : Prop := X / 5 ≤ x ∧ (x : ℝ) ≤ X / 4
def RightBand (X : ℝ) (y : ℕ) : Prop := X / 3 ≤ y ∧ (y : ℝ) ≤ 7 * X / 20

structure Pair (p g : ℕ) (R : ℝ) : Prop where
  gap : Gap p g
  lo : Isolated p R
  hi : Isolated (p + g) R

structure Third (N x y : ℕ) (R' : ℝ) : Prop where
  prime : Nat.Prime (N - x - y)
  isolated : Isolated (N - x - y) R'

structure LeftHit (X R : ℝ) (D : ℕ) (e : Edge) (x : ℕ) : Prop where
  band : LeftBand X x
  residue : x ≡ 1 [MOD D]
  pair : Pair (x + e.1) (width e) R

structure RightHit (X R : ℝ) (D z : ℕ) (e : Edge) (y : ℕ) : Prop where
  band : RightBand X y
  residue : y ≡ z [MOD D]
  pair : Pair (y - e.2) (width e) R

lemma Isolated.mono (h : Isolated p R) (hR : R' ≤ R) : Isolated p R' :=
  fun s hs hn => hR.trans_lt (h s hs hn)

lemma Pair.mono (h : Pair p g R) (hR : R' ≤ R) : Pair p g R' :=
  ⟨h.gap,h.lo.mono hR,h.hi.mono hR⟩

lemma Many.mono {α : Type*} {P P' : α → Prop} (h : Many B P)
    (hf : ∀ a, P a → P' a) : Many B P' := by
  obtain ⟨T,hT,ht⟩ := h
  exact ⟨T,hT,fun a ha => hf a (ht _ ha)⟩

lemma Many.map {α β : Type*} {P : α → Prop} {Q : β → Prop} (h : Many B P)
    (f : α → β) (hf : ∀ a, P a → Q (f a))
    (hi : ∀ a b, P a → P b → f a = f b → a = b) : Many B Q := by
  classical
  obtain ⟨T,hT,ht⟩ := h
  refine ⟨T.image f,?_,?_⟩
  · rw [card_image_iff.mpr (show Set.InjOn f T from
      fun a ha b hb => hi a b (ht _ ha) (ht _ hb))]
    exact hT
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact hf a (ht _ ha)

lemma Many.exists {α : Type*} {P : α → Prop} (h : Many B P) (hb : 0 < B) :
    ∃ a, P a := by
  obtain ⟨T,hT,ht⟩ := h
  have hpos : 0 < (T.card : ℝ) := hb.trans_le hT
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨a,ht _ ha⟩

lemma offset_le (_hX : 0 < X) (hD : (D : ℝ) ≤ X/100)
    (F : Frame S d D) (he : e ∈ edges S) (hy : RightBand X y) : e.2 ≤ y := by
  have hb : (e.2 : ℝ) ≤ D := by exact_mod_cast F.bound _ (mem_edges.mp he).2.1
  exact Nat.cast_le.mp (show (e.2 : ℝ) ≤ y by linarith [hy.1])

lemma right_residue (F : Frame S d D) (he : e ∈ edges S)
    (hy : e.2 ≤ y) (hm : y ≡ z [MOD D]) : y - e.2 ≡ z [MOD width e] := by
  have hx : (y - e.2) + e.2 ≡ y - e.2 [MOD width e] :=
    Nat.add_modEq_left_iff.mpr (F.aligned_right he)
  rw [Nat.sub_add_cancel hy] at hx
  exact hx.symm.trans (hm.of_dvd (F.divides _ he))

lemma distinct_of_order {a b c' d' e' : ℕ}
    (hab : a < b) (hbc : b < c') (hcd : c' < d') (hde : d' < e') :
    [a,b,c',d',e'].Nodup := by
  simp [List.nodup_cons]
  omega

/-- Arithmetic and geometry of the gluing step. -/
theorem assemble (hX : 0 < X) (hD : (D : ℝ) ≤ X/100)
    (F : Frame S d D) (he : e ∈ edges S) (hn : Target X N)
    (hc : Compatible D N z) (hl : LeftHit X (c * H X) D e x)
    (hr : RightHit X (c * H X) D z e y) (ht : Third N x y (c * H₀ X)) :
    Witness X c N (width e) (x + e.1) (y - e.2) (N - x - y) := by
  have hby := offset_le hX hD F he hr.band
  have hba : e.1 < e.2 := (mem_edges.mp he).2.2
  have hb : (e.2 : ℝ) ≤ D := by exact_mod_cast F.bound _ (mem_edges.mp he).2.1
  obtain ⟨hx,hx'⟩ := hl.band
  obtain ⟨hy,hy'⟩ := hr.band
  obtain ⟨_,hn₁,hn₂⟩ := hn
  have hsum : x + y ≤ N := by
    exact Nat.cast_le (α := ℝ) |>.mp (by push_cast; linarith)
  have hpq : x + e.2 < y - e.2 := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_sub hby, Nat.cast_add]; linarith
  have hqr : y < N - x - y := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_sub (by omega : y ≤ N-x), Nat.cast_sub (by omega : x ≤ N)]
    linarith
  have hs : (x + e.1) ≡ 1 [MOD width e] :=
    (Nat.add_modEq_left_iff.mpr (F.aligned _ he)).trans (hl.residue.of_dvd (F.divides _ he))
  have hq := right_residue F he hby hr.residue
  refine ⟨?_,?_,hl.pair.gap,hr.pair.gap,ht.prime,?_,?_,
    (symmetric_iff_modEq hl.pair.gap.left.one_le).mpr hs,?_,?_,ht.isolated⟩
  · unfold width; omega
  · unfold width; omega
  · apply distinct_of_order <;> unfold width <;> omega
  · have hlow : X/10 ≤ x := by linarith
    have hupp : ((N - x - y : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_sub (by omega : y ≤ N-x), Nat.cast_sub (by omega : x ≤ N)]
      linarith
    intro t h
    simp only [List.mem_cons, List.not_mem_nil, or_false, width] at h
    exact ⟨hlow.trans (Nat.cast_le.mpr (by omega)), (Nat.cast_le.mpr (by omega)).trans hupp⟩
  · intro hco
    have hh := hc.symmetric ((F.coprime he).mp hco)
    exact (symmetric_iff_modEq hr.pair.gap.left.one_le).mpr
      (hq.trans (hh.of_dvd (F.divides _ he)))
  · intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hl.pair.lo
    · exact hl.pair.hi
    · exact hr.pair.lo
    · exact hr.pair.hi

/-- Count distinct lower endpoints, then pairs of completions. Neither
change of variables loses multiplicity. -/
theorem assemble_many {extra : ℕ → Prop} (hX : 0 < X) (hD : (D : ℝ) ≤ X/100)
    (F : Frame S d D) (he : e ∈ edges S) (hn : Target X N)
    (hc : Compatible D N z)
    (hex : ∀ q, q ≡ z [MOD width e] → extra q)
    (h : Many B fun x => LeftHit X (c * H X) D e x ∧
      Many B fun y => RightHit X (c * H X) D z e y ∧ Third N x y (c * H₀ X)) :
    Representations X c B N (width e) extra := by
  apply h.map (fun x => x + e.1) _ (fun _ _ _ _ => Nat.add_right_cancel)
  intro x hx
  apply hx.2.map (fun y => (y - e.2, N - x - y))
  · rintro y ⟨hy,ht⟩
    have hb := offset_le hX hD F he hy.band
    exact ⟨assemble hX hD F he hn hc hx.1 hy ht, hex _ (right_residue F he hb hy.residue)⟩
  · intro i j hi hj hij
    have h1 := offset_le hX hD F he hi.1.band
    have h2 := offset_le hX hD F he hj.1.band
    have heq : i - e.2 = j - e.2 := congrArg Prod.fst hij
    omega

end Goldbach
