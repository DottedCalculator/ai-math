import Goldbach.Shared.Left
import Analytic.Phase

/-! # Orthogonality on a full grid of numerators -/
namespace Goldbach.Shared
open Finset Weights _root_.Goldbach.Fourier ComplexConjugate
noncomputable section

def test (α : Local) (Q : ℕ) (r : ℚ) (n : ℕ) :=
  (Shared.factor α r:ℂ) * wave ((r:ℝ)/Q) n

def plane (Q d i : ℕ) (n : ℕ) := wave (((i:ℝ)/d)/Q) n

variable {Q a d : ℕ} {f : Mass} {I : Finset ℚ} {P S : SetP} {α β : Local}

lemma same_residue {x y : ℕ} (hx : x ≡ a [MOD Q]) (hy : y ≡ a [MOD Q]) :
    (x:ℝ)-y = Q * ((↑(x/Q):ℝ) - ↑(y/Q)) := by
  have hx' : (↑(x%Q):ℝ) + Q*(↑(x/Q):ℝ) = x := by exact_mod_cast Nat.mod_add_div x Q
  have hy' : (↑(y%Q):ℝ) + Q*(↑(y/Q):ℝ) = y := by exact_mod_cast Nat.mod_add_div y Q
  rw [show x%Q = y%Q from hx.trans hy.symm] at hx'
  linarith

lemma same_quotient {x y : ℕ} (hx : x ≡ a [MOD Q]) (hy : y ≡ a [MOD Q])
    (he : x/Q ≡ y/Q [MOD d]) : x ≡ y [MOD d] := by
  have hmod := ((he.mul_left' Q).of_dvd (dvd_mul_left d Q)).add_left (x%Q)
  have heq : x%Q = y%Q := hx.trans hy.symm
  rw [Nat.mod_add_div,heq,Nat.mod_add_div] at hmod
  exact hmod

lemma quotient_grid (hq : 0 < Q) (hd : 0 < d) (hf : f.On fun x => x ≡ a [MOD Q]) :
    f.energy (range d) (plane Q d) =
      f.avg (fun x => f.avg (fun y => if x/Q ≡ y/Q [MOD d] then (d:ℝ) else 0)) := by
  have hq0 : 0 < (Q:ℝ) := by exact_mod_cast hq
  have ident (i : ℕ) :
      (↑(‖f.amp (plane Q d i)‖ ^ 2):ℂ) =
      ∑ x ∈ f.carrier, ∑ y ∈ f.carrier, ((f.w x:ℂ) * f.w y) *
        e ((i:ℝ)/d * (↑(x/Q) - ↑(y/Q):ℝ)) := by
    rw [Complex.sq_norm,←Complex.mul_conj,Mass.amp]
    simp only [map_sum,map_mul,Complex.conj_ofReal, sum_mul_sum,plane,wave]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    have he : (i:ℝ)/d * (↑(x/Q) - ↑(y/Q):ℝ) = i/d/Q*x - i/d/Q*y := by
      rw [←mul_sub,same_residue (hf _ hx) (hf _ hy),←mul_assoc,div_mul_cancel₀ _ hq0.ne']
    rw [he,e_sub]
    ring
  apply Complex.ofReal_injective
  rw [Mass.energy,Complex.ofReal_sum]
  simp_rw [ident]
  rw [sum_comm,Mass.avg,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,Mass.avg,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [←mul_sum,orthogonal hd,Complex.ofReal_mul,←mul_assoc]
  split <;> simp

lemma grid_bound (hq : 0 < Q) (hf : f.On fun x => x ≡ a [MOD Q])
    (hp : Primes P) (hI : Spectrum I P) (β : Local) (hS : S ∈ terms I) :
    f.energy (I.filter (fun r => pieces r = S)) (test β Q) ≤
      f.avg (fun x => f.avg (collision β S x)) := by
  let d := period S
  have hd : 0 < d := (hp.sub (terms_sub hp hI hS)).pos
  let T := I.filter (fun r => pieces r = S)
  have recov (r : ℚ) (hr : r ∈ T) : (r.num.toNat:ℚ)/d = r := by
    obtain ⟨hi,hs⟩ := mem_filter.mp hr
    have hn : (r.num.toNat:ℚ) = r.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hI.inside r hi).1)
    rw [hn,show d = r.den from (congrArg period hs.symm).trans (period_pieces hp (hI.period _ hi)),Rat.num_div_den]
  have hsub : T.image (fun r => r.num.toNat) ⊆ range d := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    have hh := (div_lt_one (by positivity : 0 < (d:ℚ))).mp
      ((recov r hr).trans_lt (hI.inside _ (mem_filter.mp hr).1).2)
    exact mem_range.mpr (by exact_mod_cast hh)
  have hinj : Set.InjOn (fun r : ℚ => r.num.toNat) T := by
    intro r hr s hs he
    exact (recov r hr).symm.trans ((congrArg (fun n : ℕ => (n:ℚ)/d) he).trans (recov s hs))
  let F := mult β S
  calc
    _ = f.energy (T.image (fun r => r.num.toNat)) (plane Q d) * F^2 := by
      rw [Mass.energy,Mass.energy,sum_mul,sum_image hinj]
      apply sum_congr rfl
      intro r hr
      have he := congrArg (fun v : ℚ => (v:ℝ)) (recov r hr)
      push_cast at he
      have eh : test β Q r = fun n => (F:ℂ) * plane Q d r.num.toNat n := by
        funext n
        rw [test,Shared.factor,(mem_filter.mp hr).2,plane,he]
      rw [eh,Mass.amp_mul_left,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
    _ ≤ f.energy (range d) (plane Q d) * F^2 := by
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by
      rw [quotient_grid hq hd hf,←Mass.avg_mul]
      apply f.avg_mono
      intro x hx
      rw [←Mass.avg_mul]
      apply f.avg_mono
      intro y hy
      unfold collision
      by_cases he : x/Q ≡ y/Q [MOD d]
      · rw [ite_eq_left he,ite_eq_left (same_quotient (hf _ hx) (hf _ hy) he),cost_eq]
      rw [ite_eq_right he,zero_mul]
      split <;> first | exact cost_nn .. | exact le_rfl

lemma gram_test (f : Mass) (α : Local) (Q : ℕ) (r s : ℚ)
    (hr : 0 ≤ Shared.factor α r) (hs : 0 ≤ Shared.factor α s) :
    f.gram (test α Q) r s =
      Shared.factor α r * Shared.factor α s * ‖f.amp (wave (((r-s:ℚ):ℝ)/Q))‖ := by
  have h (x : ℕ) : test α Q r x * conj (test α Q s x) =
      ((Shared.factor α r * Shared.factor α s:ℝ):ℂ) * wave (((r-s:ℚ):ℝ)/Q) x := by
    simp only [test,wave,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,
      Rat.cast_sub,sub_div,sub_mul,e_sub]
    ring
  unfold Mass.gram
  simp_rw [h]
  rw [Mass.amp_mul_left,norm_mul,Complex.norm_of_nonneg (mul_nonneg hr hs)]

end
end Goldbach.Shared
