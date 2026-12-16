import Goldbach.Power.Schedule
import Goldbach.Triple.Factorial
import Goldbach.Sharp.Scales
import Goldbach.Weights.RowGeometry
import Goldbach.Strings.Block

/-! # One modulus containing the prescribed powers of all candidate gaps -/
namespace Goldbach.Power.Schedule
open Finset Triple Weights
noncomputable section
open Classical

variable {k b t u : ℕ} (C : Schedule k b)

def diameter (t : ℕ) := C.L*t

def modulus (t : ℕ) := C.diameter t * ∏ e ∈ C.E t, e.g^b

def Smooth (u t : ℕ) := ∀ f ∈ C.F, SmoothAt u (f t)

lemma size_pos (h : 0 < t) : 0 < C.diameter t := Nat.mul_pos C.pos h

lemma lower (t : ℕ) : t ≤ C.diameter t := Nat.le_mul_of_pos_left t C.pos

lemma gap_function (ht : C.T ≤ t) {e : Route} (he : e ∈ C.E t) :
    ∃ f ∈ C.F, e.g = f t := by
  obtain ⟨hp,hu,hu',_⟩ := (C.system t ht).positions e he
  obtain ⟨f,hf,h⟩ := C.widths t ht (e.u,e.u+e.g)
    (mem_edges.mpr ⟨hu,hu',Nat.lt_add_of_pos_right hp⟩)
  exact ⟨f,hf,by simpa only [width,Nat.add_sub_cancel_left] using h⟩

lemma gap_size (ht : C.T ≤ t) {e : Route} (he : e ∈ C.E t) :
    t ≤ e.g ∧ e.g ≤ C.diameter t := by
  obtain ⟨f,hf,heq⟩ := C.gap_function ht he
  rw [heq]
  exact C.range f hf t ht

lemma common (t : ℕ) : C.diameter t ∣ C.modulus t := dvd_mul_right ..

lemma contains {e : Route} (he : e ∈ C.E t) : e.g^b ∣ C.modulus t :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem _ he) _

lemma mod_pos (ht : C.T ≤ t) (h : 0 < t) : 0 < C.modulus t :=
  Nat.mul_pos (C.size_pos h) (prod_pos (fun e he =>
    pow_pos ((C.system t ht).positions e he).1 _))

lemma mod_upper (ht : C.T ≤ t) (h : 0 < t) :
    C.modulus t ≤ C.diameter t ^ (b*C.K+1) := by
  rw [modulus,pow_succ',pow_mul]
  apply Nat.mul_le_mul_left
  exact (prod_le_pow_card _ _ _ (fun e he => Nat.pow_le_pow_left (C.gap_size ht he).2 b)).trans
    (Nat.pow_le_pow_right (pow_pos (C.size_pos h) _) (C.count t))

lemma mod_smooth (ht : C.T ≤ t) (hL : C.L ≤ u) (hs : C.Smooth u t) :
    SmoothAt u (C.modulus t) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · rcases hp.dvd_mul.mp hd with hd|hd
    · exact (Nat.le_of_dvd C.pos hd).trans hL
    exact hs _ C.id_mem p hp hd
  obtain ⟨e,he,hg⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨f,hf,heq⟩ := C.gap_function ht he
  exact hs f hf p hp (heq ▸ hp.dvd_of_dvd_pow hg)

lemma apart (ht : C.T ≤ t) {R : ℝ} (hr : R < t) : Strings.Apart (C.S t) R := by
  have step (i : ℕ) (hi : i ∈ C.S t) (j : ℕ) (hj : j ∈ C.S t) (h : i < j) :
      R < (j:ℝ) - i := by
    obtain ⟨f,hf,he⟩ := C.widths t ht (i,j) (mem_edges.mpr ⟨hi,hj,h⟩)
    have hl : t ≤ j-i := (C.range _ hf _ ht).1.trans_eq he.symm
    rw [←Nat.cast_sub h.le]
    exact hr.trans_le (Nat.cast_le.mpr hl)
  intro i hi j hj hn
  rcases hn.lt_or_gt with h|h
  · rw [abs_sub_comm]
    exact (step i hi j hj h).trans_le (le_abs_self _)
  exact (step j hj i hi h).trans_le (le_abs_self _)

lemma frame (ht : C.T ≤ t) {p : ℕ} {x : ℝ} (hs : C.Smooth (Sharp.cut p x) t) :
    RowFrame (C.S t) 1 (C.diameter t) (Sharp.wheel p x (C.modulus t)) := by
  refine ⟨?_,fun _ _ => one_dvd _,?_⟩
  · intro i hi
    by_cases h : i = 0
    · exact h ▸ Nat.zero_le _
    obtain ⟨f,hf,hf'⟩ := C.widths t ht (0,i) (mem_edges.mpr
      ⟨(C.system t ht).zero,hi,Nat.pos_of_ne_zero h⟩)
    simp only [width,Nat.sub_zero] at hf'
    exact hf'.trans_le (C.range f hf t ht).2
  intro e he r hr hd
  obtain ⟨f,hf,heq⟩ := C.widths t ht _ he
  rw [heq] at hd
  exact dvd_mul_of_dvd_right (hr.dvd_primorial_iff.mpr (hs f hf r hr hd)) _

end
end Goldbach.Power.Schedule
