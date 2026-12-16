import Analytic.Mellin

/-! # Removing the Riesz weight

Use the same increment X^(63/64) for every endpoint in [1,X].
This is important for interval differences with fixed ambient scale X.
-/
open OAI.LargePrimeGaps
namespace Goldbach.Analytic
noncomputable section

def inc (X : ℝ) := X ^ (63/64:ℝ)

lemma inc_ge {X : ℝ} (hx : 1 ≤ X) : 1 ≤ inc X :=
  Real.one_le_rpow hx (by norm_num)

lemma inc_le {X : ℝ} (hx : 1 ≤ X) : inc X ≤ X := by
  simpa only [inc,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
    (show (63:ℝ)/64 ≤ 1 by norm_num)

lemma inc_sq {X : ℝ} (hx : 0 < X) : inc X ^ 2 = X * X^leftLine := by
  rw [inc,sq, ← Real.rpow_add hx,show (63:ℝ)/64+63/64 = 1+leftLine by unfold leftLine; norm_num,
    Real.rpow_add hx,Real.rpow_one]

lemma weighted_uniform (grh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ X y : ℝ, 1 ≤ X → 1 ≤ y → y ≤ 2*X →
        ‖weightedPrefix (primeCoefficients χ) y - characterMain χ*(y:ℂ)^2/2‖ ≤
          C * Real.sqrt ((q:ℝ)+2) * inc X ^ 2 := by
  obtain ⟨A,hA,h⟩ := primitive_riesz grh
  refine ⟨4*A+2,by positivity,?_⟩
  intro q _ χ hp X y hX hy hy'
  have hx := zero_lt_one.trans_le hX
  have hy0 := zero_lt_one.trans_le hy
  have hl : 0 ≤ leftLine := by norm_num [leftLine]
  have hle : y^leftLine ≤ 2 * X^leftLine := by
    calc
      _ ≤ (2*X)^leftLine := Real.rpow_le_rpow hy0.le hy' hl
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hx.le]
        exact mul_le_mul_of_nonneg_right (by simpa using
          (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num)
          (show leftLine ≤ 1 by norm_num [leftLine]))) (by positivity)
  have he : weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2 =
      (y:ℂ)*(rieszSum (primeCoefficients χ) y-characterMain χ*(y:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hy0]
    ring
  rw [he,norm_mul,Complex.norm_of_nonneg hy0.le,inc_sq hx]
  have hq : 1 ≤ Real.sqrt ((q:ℝ)+2) := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) q])
  have h1 := one_le_mul_of_one_le_of_one_le hq (Real.one_le_rpow hX hl)
  calc
    _ ≤ 2*X * (A * Real.sqrt ((q:ℝ)+2) * y^leftLine + 1) :=
      mul_le_mul hy' (h q χ hp y hy) (norm_nonneg _) (by positivity)
    _ ≤ 2*X * (A * Real.sqrt ((q:ℝ)+2) * (2 * X^leftLine) +
         Real.sqrt ((q:ℝ)+2) * X^leftLine) := by gcongr
    _ = _ := by ring

theorem primitive_prefix (grh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ X x : ℝ, 2 ≤ X → 1 ≤ Real.log X → 1 ≤ x → x ≤ X →
        ‖primeCharacterError x χ‖ ≤
          C * Real.sqrt ((q:ℝ)+2) * inc X * Real.log X := by
  obtain ⟨A,hA,h⟩ := weighted_uniform grh
  refine ⟨2*A+5,by positivity,?_⟩
  intro q _ χ hp X x hX hlog hx hx'
  have hX' : 1 ≤ X := by linarith
  have hx0 := zero_lt_one.trans_le hx
  have hX0 := zero_lt_one.trans_le hX'
  have hi := inc_ge hX'
  have hi0 := zero_lt_one.trans_le hi
  have hy : x + inc X ≤ 2*X := by linarith [inc_le hX']
  have hq : 1 ≤ Real.sqrt ((q:ℝ)+2) := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) q])
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+inc X⌋₊) :
      ‖primeCoefficients χ n‖ ≤ 2 * Real.log X := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (n:ℝ) ≤ x+inc X := (Nat.le_floor_iff (by linarith)).mp hu
    calc
      _ ≤ Real.log n := primeCoefficients_norm_le χ n
      _ ≤ Real.log (X^2) := Real.log_le_log hn0 (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have heq : primeCharacterError x χ =
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, primeCoefficients χ n) - characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  apply (prefix_unsmoothing hx0.le hi0 (show 0 ≤ 2 * Real.log X by linarith)
    (primeCoefficients χ) (characterMain χ) hcoeff).trans
  let V := Real.sqrt ((q:ℝ)+2)
  let E := fun y : ℝ => ‖weightedPrefix (primeCoefficients χ) y - characterMain χ*(y:ℂ)^2/2‖
  have h1 : E (x+inc X) ≤ A * V * inc X ^ 2 := h q χ hp X _ hX' (by linarith) hy
  have h2 : E x ≤ A * V * inc X ^ 2 := h q χ hp X _ hX' hx (by linarith)
  have he : (E (x+inc X) + E x) / inc X ≤ 2*A*V*inc X := by
    rw [div_le_iff₀ hi0]
    linarith only [h1,h2]
  have hd : ‖characterMain χ‖ * inc X / 2 ≤ inc X := by
    linarith [mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hi0.le]
  have ht : (inc X+1)*(2*Real.log X) ≤ 4 * inc X * Real.log X := by nlinarith
  have hv : 1 ≤ V := hq
  have ht' := le_mul_of_one_le_left (show 0 ≤ inc X * Real.log X by nlinarith) hv
  have hv0 : 0 < V := by linarith
  have he' := le_mul_of_one_le_right (show 0 ≤ 2*A*V*inc X by positivity) hlog
  change (E (x+inc X) + E x) / inc X + _ + _ ≤ (2*A+5)*V*inc X*Real.log X
  linarith only [he,hd,ht,ht',he',le_mul_of_one_le_right hi0.le hlog]

end
end Goldbach.Analytic
