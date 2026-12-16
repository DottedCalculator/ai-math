import Goldbach.Window
import Mathlib.Data.Fintype.Pi

/-!
# Divisible differences in three graphs

We only need congruences modulo the gap itself. That allows all
positions to be integers from a fixed interval. For the third graph
we first find a star whose edge lengths contain all differences of a
divisible pattern. The induction either produces that star at zero or
embeds a smaller instance among the non-neighbours of zero.
-/
namespace Goldbach.Triple
open Finset

abbrev Graph := ℕ → ℕ → Prop

def Dense (R : Graph) (k L : ℕ) : Prop :=
  ∀ T : Finset ℕ, (∀ i ∈ T, i ≤ L) → T.card = k →
    ∃ i ∈ T, ∃ j ∈ T, i < j ∧ R i j

structure Star (R : Graph) (m L z : ℕ) (V : Finset ℕ) : Prop where
  root : z ≤ L
  size : V.card = m
  bound : ∀ u ∈ V, u ≤ L
  edges : ∀ u ∈ V, ∀ v ∈ V, u < v →
    v-u ∣ u ∧ v-u ∣ z ∧ z+(v-u) ≤ L ∧ R z (z+(v-u))

variable {R : Graph} {k m L N z D a : ℕ} {V : Finset ℕ}

lemma Dense.shrink (h : Dense R (k+1) N) (f : ℕ → ℕ) (hf : StrictMono f)
    (hz : ∀ i ≤ L, 0 < f i) (hb : ∀ i ≤ L, f i ≤ N) (hn : ∀ i ≤ L, ¬R 0 (f i)) :
    Dense (fun i j => R (f i) (f j)) k L := by
  intro T hT hc
  have h0 : 0 ∉ T.image f := by
    intro hm
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    exact (hz i (hT _ hi)).ne' he
  have hcard : (insert 0 (T.image f)).card = k+1 := by
    rw [card_insert_of_notMem h0,card_image_of_injective _ hf.injective,hc]
  have hmax : ∀ i ∈ insert 0 (T.image f), i ≤ N := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hb _ (hT j hj)
  obtain ⟨x,hx,y,hy,hxy,he⟩ := h _ hmax hcard
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_insert.mp hy).resolve_left (by omega))
  rcases mem_insert.mp hx with rfl|hx
  · exact (hn j (hT _ hj) he).elim
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨i,hi,j,hj,hf.lt_iff_lt.mp hxy,he⟩

lemma Star.lift (hd : 0 < D) (h : Star (fun i j => R (D*(a+i)) (D*(a+j))) m L z V)
    (hA : ∀ i, 0 < i → i ≤ L → i ∣ a) (hmax : D*(a+L) ≤ N) :
    Star R m N (D*(a+z)) (V.image (D * ·)) := by
  refine ⟨(Nat.mul_le_mul_left D (Nat.add_le_add_left h.root a)).trans hmax,
    (card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel hd)).trans h.size,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (Nat.mul_le_mul_left _ ((h.bound i hi).trans (Nat.le_add_left _ _))).trans hmax
  intro x hx y hy hlt
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hij := Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨hu,hz,hb,he⟩ := h.edges _ hi _ hj hij
  have hdiv := hA (j-i) (Nat.sub_pos_of_lt hij) ((Nat.sub_le _ _).trans (h.bound _ hj))
  rw [←Nat.mul_sub,←Nat.mul_add,add_assoc]
  exact ⟨mul_dvd_mul_left D hu,mul_dvd_mul_left D (dvd_add hdiv hz),
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hb a)).trans hmax,he⟩

lemma Star.at_zero (hV : V.card = m) (hp : Pattern V) (ha : 0 < a)
    (hb : ∀ i ∈ V, a*i ≤ N) (he : ∀ i ∈ V, ∀ j ∈ V, i < j → R 0 ((j-i)*a)) :
    Star R m N 0 (V.image (a * ·)) := by
  refine ⟨Nat.zero_le _,(card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel ha)).trans hV,
    ?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hb _ hi
  intro x hx y hy hlt
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hij := Nat.lt_of_mul_lt_mul_left hlt
  have hdiv : j-i ∣ i := hp.aligned (i,j) (mem_edges.mpr ⟨hi,hj,hij⟩)
  rw [zero_add,←Nat.mul_sub]
  refine ⟨mul_dvd_mul_left a hdiv,dvd_zero _,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.sub_le j i)).trans (hb _ hj)
  rw [mul_comm]; exact he i hi j hj hij

theorem stars (k m : ℕ) (hm : 2 ≤ m) :
    ∃ L : ℕ, m ≤ L ∧ ∀ R, Dense R k L → ∃ z V, Star R m L z V := by
  classical
  induction k with
  | zero =>
    refine ⟨m,le_rfl,?_⟩
    intro R h
    obtain ⟨i,hi,_⟩ := h ∅ (by simp) rfl
    exact (notMem_empty _ hi).elim
  | succ k ih =>
    obtain ⟨L,hl,H⟩ := ih
    let a := L.factorial
    have ha : 0 < a := L.factorial_pos
    let β := Fin (L+1) → Bool
    obtain ⟨S,hS,hp⟩ := exists_pattern (ramseySize (Fintype.card β) m)
    let N := S.sup id * (a+L) + m
    refine ⟨N,Nat.le_add_left ..,?_⟩
    intro R hr
    let col : Edge → β := fun e i => decide (R 0 (width e * (a+i.val)))
    obtain ⟨V,hV,hv,C,hC⟩ := monochromatic col m S hS.ge
    have hc (i : Fin (L+1)) (x : ℕ) (hx : x ∈ V) (y : ℕ) (hy : y ∈ V) (hlt : x < y) :
        R 0 ((y-x)*(a+i.val)) ↔ C i = true := by
      have h := congrFun (hC (x,y) (mem_edges.mpr ⟨hx,hy,hlt⟩)) i
      change decide (R 0 ((y-x)*(a+i.val))) = C i at h
      rw [←h,decide_eq_true_iff]
    have hb (x : ℕ) (hx : x ∈ V) : x * (a+L) ≤ N :=
      (Nat.mul_le_mul_right _ (le_sup (f:=id) (hV hx))).trans (Nat.le_add_right ..)
    by_cases h : ∃ i, C i = true
    · obtain ⟨i,hi⟩ := h
      have hp' : Pattern V :=
        ⟨fun _ h => hp.positive _ (hV h),fun _ h => hp.aligned _ (edges_mono hV h)⟩
      refine ⟨_,_,Star.at_zero (a:=a+i.val) hv hp' (by omega) ?_
        (fun x hx y hy hxy => (hc i x hx y hy hxy).mpr hi)⟩
      intro x hx
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (by omega : a+i.val ≤ a+L)).trans (hb x hx)
    obtain ⟨x,hx,y,hy,hxy,_⟩ := first_two (show 2 ≤ V.card by omega)
    let D := y-x
    have hd : 0 < D := Nat.sub_pos_of_lt hxy
    have hmax : D * (a+L) ≤ N :=
      (Nat.mul_le_mul_right _ (Nat.sub_le y x)).trans (hb y hy)
    let f := fun i => D * (a+i)
    have hf : StrictMono f := by
      intro i j hij
      exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hij _) hd
    have he : Dense (fun i j => R (f i) (f j)) k L := by
      apply hr.shrink f hf (fun i _ => Nat.mul_pos hd (by omega))
        (fun i hi => (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi a)).trans hmax)
      intro i hi he
      exact h ⟨⟨i,by omega⟩,(hc _ x hx y hy hxy).mp he⟩
    obtain ⟨z,V',hv'⟩ := H _ he
    exact ⟨_,_,Star.lift hd hv' (fun _ hp hl => Nat.dvd_factorial hp hl) hmax⟩

end Goldbach.Triple
