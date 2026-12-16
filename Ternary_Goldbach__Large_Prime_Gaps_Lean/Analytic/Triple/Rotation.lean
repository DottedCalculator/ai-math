import Analytic.Triple.Grid

/-! # Translating the cyclic grid and Fourier inversion -/
namespace Goldbach.Triple
open Finset Real ComplexConjugate _root_.Goldbach.Fourier
noncomputable section

def turn (m a b x : ℕ) := (x+b+m-a)%m

variable {m a b x y : ℕ}

lemma turn_lt (hm : 0 < m) (a b x : ℕ) : turn m a b x < m := Nat.mod_lt _ hm

lemma turn_eq (ha : a < m) (b x : ℕ) : turn m a b x + a ≡ x+b [MOD m] := by
  apply ((Nat.mod_modEq _ _).add_right a).trans
  rw [Nat.sub_add_cancel (by omega : a ≤ x+b+m)]
  exact Nat.add_modulus_modEq_iff.mpr .rfl

lemma turn_inv (ha : a < m) (hb : b < m) (hx : x < m) : turn m b a (turn m a b x) = x := by
  have h := (turn_eq hb a (turn m a b x)).trans (turn_eq ha b x)
  exact (Nat.ModEq.add_right_cancel' b h).eq_of_lt_of_lt (turn_lt (by omega) ..) hx

lemma turn_inside {v : ℕ} (ha : a ∈ Icc 1 v) (hb : b ∈ Icc 1 v)
    (hx : x ∈ Icc (2*v) (6*v)) : turn (32*v) a b x ∈ Ioc 0 (8*v) := by
  simp only [mem_Icc] at ha hb hx
  have h := (turn_eq (show a < 32*v by omega) b x)
  have h' : turn (32*v) a b x ≡ x+b-a [MOD 32*v] := by
    apply Nat.ModEq.add_right_cancel' a
    rw [Nat.sub_add_cancel (by omega : a ≤ x+b)]
    exact h
  rw [h'.eq_of_lt_of_lt (turn_lt (by omega) ..) (by omega)]
  exact mem_Ioc.mpr (by omega)

lemma grid_wave (hm : 0 < m) (h : x ≡ y [MOD m]) (i : ℕ) :
    wave ((i:ℝ)/m) x = wave ((i:ℝ)/m) y := by
  have he := (e_cell hm x y).mpr h
  have h' : e ((i:ℝ)/m*x - (i:ℝ)/m*y) = 1 := by
    obtain ⟨l,hl⟩ := (e_one_iff _).mp he
    apply (e_one_iff _).mpr
    exact ⟨l * (i:ℤ),by push_cast; rw [←hl]; ring⟩
  unfold wave
  rw [show (i:ℝ)/m*x = (i:ℝ)/m*x-i/m*y+i/m*y by ring,e_add,h',one_mul]

lemma wave_sum (α : ℝ) (x y : ℕ) : wave α (x+y) = wave α x * wave α y := by
  rw [wave,wave,wave,Nat.cast_add,mul_add,e_add]

lemma wave_conj (α : ℝ) (x : ℕ) : wave α x * conj (wave α x) = 1 := by
  rw [wave,←e_sub,sub_self,e0]

lemma turn_phase (ha : a < m) (b x i : ℕ) :
    wave ((i:ℝ)/m) x =
      wave ((i:ℝ)/m) (turn m a b x) * (wave ((i:ℝ)/m) a * conj (wave ((i:ℝ)/m) b)) := by
  have he := grid_wave (by omega : 0 < m) (turn_eq ha b x) i
  rw [wave_sum,wave_sum] at he
  rw [←mul_assoc,he,mul_assoc,wave_conj,mul_one]

lemma turn_hat (ha : a < m) (hb : b < m) (f : Signal) (i : ℕ) :
    hat m (fun x => f (turn m a b x)) i =
      hat m f i * (wave ((i:ℝ)/m) a * conj (wave ((i:ℝ)/m) b)) := by
  rw [hat,hat,ft,ft,sum_mul]
  apply sum_bij (fun x _ => turn m a b x)
  · exact fun _ _ => mem_range.mpr (turn_lt (by omega) ..)
  · intro x hx y hy he
    exact (turn_inv ha hb (mem_range.mp hx)).symm.trans
      ((congrArg (turn m b a) he).trans (turn_inv ha hb (mem_range.mp hy)))
  · intro x hx
    exact ⟨_,mem_range.mpr (turn_lt (by omega) ..),turn_inv hb ha (mem_range.mp hx)⟩
  intro x _
  rw [mul_assoc,←turn_phase ha]

lemma inversion (hm : 0 < m) (f : Signal) (hx : x < m) :
    (∑ i ∈ range m, hat m f i * conj (wave ((i:ℝ)/m) x)) = (m:ℂ) * f x := by
  have he (i n : ℕ) : (f n:ℂ) * wave ((i:ℝ)/m) n * conj (wave ((i:ℝ)/m) x) =
      f n * e ((i:ℝ)/m * (n-x:ℝ)) := by rw [wave,wave,mul_sub,e_sub,mul_assoc]
  simp only [hat,ft,sum_mul,he]
  rw [sum_comm,sum_eq_single_of_mem x (mem_range.mpr hx)]
  · rw [←mul_sum,orthogonal hm,ite_eq_left (Nat.ModEq.refl _),mul_comm]
  intro n hn hne
  have hh : ¬n ≡ x [MOD m] := fun h => hne (h.eq_of_lt_of_lt (mem_range.mp hn) hx)
  rw [←mul_sum,orthogonal hm,ite_eq_right hh,mul_zero]

end
end Goldbach.Triple
