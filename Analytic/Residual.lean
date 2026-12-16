import Analytic.Model
import Goldbach.Mixing

/-!
# The residual packet

Use a cyclic Fourier expansion on the original prime variable, with a
period larger than X. This works also for sparse masses supported on
progressions. Parseval bounds the two energies separately.
-/
namespace Goldbach.Fourier
open Finset ComplexConjugate
noncomputable section

def frequencies (m i : ℕ) (x : ℕ) := wave ((i:ℝ)/m) x

lemma grid_parseval {m : ℕ} (hm : 0 < m) (μ : Mass) (hsize : μ.On (· < m)) :
    μ.energy (range m) (frequencies m) =
      (m:ℝ) * ∑ x ∈ μ.carrier, μ.w x ^ 2 := by
  have ident (i : ℕ) :
      (↑(‖μ.amp (frequencies m i)‖ ^ 2):ℂ) =
      ∑ x ∈ μ.carrier, ∑ y ∈ μ.carrier, ((μ.w x:ℂ) * μ.w y) *
        e ((i:ℝ)/m * (x - y:ℝ)) := by
    rw [Complex.sq_norm,←Complex.mul_conj,Mass.amp]
    simp only [map_sum,map_mul,Complex.conj_ofReal, sum_mul_sum,frequencies,wave]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [mul_sub,e_sub]
    ring
  apply Complex.ofReal_injective
  rw [Mass.energy,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [ident]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,sum_eq_single_of_mem x hx]
  · rw [←mul_sum,orthogonal hm,ite_eq_left (Nat.ModEq.refl x),Complex.ofReal_pow]
    ring
  intro y hy hne
  have hn : ¬x ≡ y [MOD m] := fun hh =>
    hne (hh.eq_of_lt_of_lt (hsize x hx) (hsize y hy)).symm
  rw [←mul_sum,orthogonal hm,ite_eq_right hn,mul_zero]

lemma grid_cap {m : ℕ} (hm : 0 < m) {μ : Mass} (ht : μ.total = 1)
    (hsize : μ.On (· < m)) {u : ℝ} (hu : μ.Cap u) :
    μ.energy (range m) (frequencies m) ≤ (m:ℝ)*u := by
  rw [grid_parseval hm μ hsize]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ x ∈ μ.carrier, μ.w x * u := by
      apply sum_le_sum
      intro x hx
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hu x hx) (μ.nonneg x hx)
    _ = _ := by rw [← sum_mul]; change μ.total * u = u; rw [ht,one_mul]

def remainder (P : Line) (W : SievePoly) (Z : ℝ) (l h N m : ℕ) : Packet where
  ι := ℕ
  I := range m
  left := frequencies m
  right := frequencies m
  a i := series l h (residual P W Z) ((i:ℝ)/m * P.Q) *
    e ((i:ℝ)/m * ((P.A:ℝ)-N)) / (m:ℂ)

variable {X Z : ℝ} {P : Line} {W : SievePoly} {l h N m : ℕ}

theorem remainder_value (hm : 0 < m) (hmax : P.val h < m)
    {x y t : ℕ} (ht : t ∈ Ioc l h) (hs : P.val t + x + y = N) :
    (remainder P W Z l h N m).value x y = (residual P W Z t).re := by
  have he (i n : ℕ) :
      (residual P W Z n * wave ((i:ℝ)/m * P.Q) n * e ((i:ℝ)/m * ((P.A:ℝ)-N)) / (m:ℂ)) *
        frequencies m i x * frequencies m i y =
      residual P W Z n / (m:ℂ) * e ((i:ℝ)/m * ((P.val n:ℝ) - P.val t)) := by
    have hs' : (P.val t:ℝ) + x + y = N := by exact_mod_cast hs
    have hphase :
        ((i:ℝ)/m * P.Q * n) + (i:ℝ)/m * ((P.A:ℝ)-N) + (i:ℝ)/m*x + (i:ℝ)/m*y =
        (i:ℝ)/m * ((P.val n:ℝ) - P.val t) := by
      rw [← hs',show P.val n = P.A + P.Q*n from rfl]; push_cast; ring
    unfold frequencies wave
    rw [← hphase, e_add,e_add,e_add]
    ring
  apply congrArg Complex.re
  change (∑ i ∈ range m, series l h (residual P W Z) ((i:ℝ)/m * P.Q) *
        e ((i:ℝ)/m * ((P.A:ℝ)-N)) / (m:ℂ) *
        frequencies m i x * frequencies m i y) = _
  simp only [series,div_eq_mul_inv,sum_mul]
  have he' := he
  simp only [div_eq_mul_inv] at he'
  simp_rw [he']
  have horth := orthogonal hm
  simp only [div_eq_mul_inv] at horth
  rw [sum_comm,sum_eq_single_of_mem t ht]
  · rw [←mul_sum,horth,ite_eq_left (Nat.ModEq.refl _)]
    have : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  intro n hn hne
  have bound : ∀ j ∈ Ioc l h, P.val j < m :=
    fun _ hj => (P.mono.monotone (mem_Ioc.mp hj).2).trans_lt hmax
  have hh : ¬P.val n ≡ P.val t [MOD m] := fun h =>
    hne (P.mono.injective (h.eq_of_lt_of_lt (bound n hn) (bound t ht)))
  rw [←mul_sum,horth,ite_eq_right hh,mul_zero]

theorem remainder_budget (M : Margins X Z) (hap : APAt X) (hb : Band X P l h)
    (hw : W.Small P.Q Z) {μ ν : Mass} (hm : 0 < m) (hμ : μ.total = 1) (hν : ν.total = 1)
    (hsize : μ.On (· < m)) (hsize' : ν.On (· < m))
    (hu : μ.Cap (Z/X)) (hu' : ν.Cap (Z/X)) :
    (remainder P W Z l h N m).Budget μ ν (1/8) := by
  have hz := M.Zpos
  have hx := M.Xpos
  have hmc : 0 < (m:ℝ) := by positivity
  refine Packet.budget_of_bounds _ (show 0 ≤ X/Z^4/m by positivity) ?_
    (grid_cap hm hμ hsize hu) (grid_cap hm hν hsize' hu') ?_
  · intro i _
    change ‖series _ _ _ _ * e _ / (m:ℂ)‖ ≤ _
    rw [norm_div,norm_mul,norm_e,mul_one,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (uniform_model M hap hb hw _) hmc.le
  calc
    _ = 2 / Z^3 := by field_simp; ring
    _ ≤ _ := by
      have h₁ := M.pow_le (show 1 ≤ 3 by decide)
      rw [pow_one] at h₁
      rw [div_le_iff₀ (by positivity)]
      linarith [M.z]

end
end Goldbach.Fourier
