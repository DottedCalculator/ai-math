import Goldbach.Weights.Amplitude
import Analytic.Model

/-!
# Complete Fourier coefficients and changes of period

The definition in the major-arc approximation uses a possibly nonminimal
period m·d per cell. This file puts every term on one common period.
-/
namespace Goldbach.Weights
open Finset _root_.Goldbach.Fourier
noncomputable section

def CompatiblePeriod (W : SievePoly) (M : ℕ) : Prop :=
  ∀ i ∈ W.I, (W.cell i).m ∣ M

def Periodic {α : Type*} (f : ℕ → α) (M : ℕ) := ∀ i j, i ≡ j [MOD M] → f i = f j

def complete (w : Law) (M : ℕ) (f : ℕ → ℝ) (r : ℚ) :=
  w.mean (M*r.den) (fun i => wave r i * (f i:ℂ))

variable {M m n : ℕ} {w : Law} {f : ℕ → ℝ} {P : Finset ℕ} {L : Line}

lemma complete_of_dvd (hM : 0 < M) (hf : Periodic f M) {r : ℚ} (h : r.den ∣ M) :
    complete w M f r = w.mean M (fun i => wave r i * (f i:ℂ)) := by
  apply w.mean_lift (Nat.mul_pos hM r.den_pos) (dvd_mul_right _ _)
  intro i j he
  rw [hf i j he,wave,wave,e_modEq h he]

lemma complete_zero (_hM : 0 < M) (w : Law) (f : ℕ → ℝ) :
    complete w M f 0 = w.mean M (fun i => (f i:ℂ)) := by
  simp only [complete,Rat.den_zero,mul_one,wave,Rat.cast_zero,zero_mul,e0,one_mul]

lemma complete_add (w : Law) (M : ℕ) (f g : ℕ → ℝ) (r : ℚ) :
    complete w M (fun i => f i + g i) r = complete w M f r + complete w M g r := by
  simp only [complete,Law.mean,Complex.ofReal_add,mul_add,sum_add_distrib,add_div]

lemma complete_sub (w : Law) (M : ℕ) (f g : ℕ → ℝ) (r : ℚ) :
    complete w M (fun i => f i - g i) r = complete w M f r - complete w M g r := by
  simp only [complete,Law.mean,Complex.ofReal_sub,mul_sub,sum_sub_distrib,sub_div]

lemma complete_sum {ι : Type*} (w : Law) (M : ℕ) (I : Finset ι) (f : ι → ℕ → ℝ) (r : ℚ) :
    complete w M (fun i => ∑ j ∈ I, f j i) r = ∑ j ∈ I, complete w M (f j) r := by
  simp only [complete,Complex.ofReal_sum,mul_sum]
  rw [Law.sum_mean]

lemma complete_mul (w : Law) (M : ℕ) (a : ℝ) (f : ℕ → ℝ) (r : ℚ) :
    complete w M (fun i => a * f i) r = (a:ℂ) * complete w M f r := by
  simp only [complete,Complex.ofReal_mul]
  simp_rw [mul_left_comm (wave _ _) (a:ℂ)]
  rw [Law.const_mean]

lemma periodic_indicator (c : Cell) : Periodic c.indicator c.m := by
  intro i j he
  have h : c.hits i ↔ c.hits j := ⟨he.symm.trans,he.trans⟩
  simp only [Cell.indicator,h]

lemma complete_periodic (hf : Periodic f m) {M : ℕ} (hM : 0 < M) (hd : m ∣ M)
    (w : Law) (r : ℚ) : complete w M f r = complete w m f r := by
  apply w.mean_lift (Nat.mul_pos hM r.den_pos) (Nat.mul_dvd_mul hd dvd_rfl)
  intro i j he
  rw [hf i j (he.of_dvd (dvd_mul_right ..)),wave,wave,e_modEq (dvd_mul_left ..) he]

lemma complete_cell (h : L.A.Coprime L.Q) (c : Cell) (r : ℚ) :
    complete (.prime L h) c.m c.indicator r =
      ((L.Q.totient:ℂ)/L.Q) * cellCoeff L c r := by
  rw [complete,Law.prime_mean h (Nat.mul_pos c.pos r.den_pos),cellCoeff,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  have he : (L.val i).Coprime L.Q := by
    have heq : L.val i ≡ L.A [MOD L.Q] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
    exact heq.gcd_eq.trans h
  by_cases hb : (c.m*r.den).Coprime (L.val i)
  · have hq : (L.Q:ℂ) ≠ 0 := by exact_mod_cast L.pos.ne'
    have hh : (liftCell c r i).primeDensity L = (L.Q:ℝ)/(L.Q*(c.m*r.den)).totient :=
      ite_eq_left (he.mul_right hb.symm)
    rw [ite_eq_left hb,hh]
    push_cast
    field_simp
  have ht : ¬(L.val i).Coprime (L.Q*(c.m*r.den)) :=
    fun ht => hb (ht.of_dvd_right (dvd_mul_left _ _)).symm
  have hh : (liftCell c r i).primeDensity L = 0 := ite_eq_right ht
  rw [ite_eq_right hb,hh]; simp

lemma complete_poly (h : L.A.Coprime L.Q) {W : SievePoly} (hM : 0 < M)
    (hw : CompatiblePeriod W M) (r : ℚ) :
    complete (.prime L h) M W.eval r =
      ((L.Q.totient:ℂ) / L.Q) * coeff L W r := by
  change complete _ _ (fun i => ∑ j ∈ W.I, W.a j * (W.cell j).indicator i) _ = _
  rw [complete_sum,coeff,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [complete_mul,complete_periodic (periodic_indicator _) hM (hw i hi),
    complete_cell h,mul_left_comm]

lemma complete_mean (h : L.A.Coprime L.Q) {W : SievePoly} (hM : 0 < M)
    (hw : CompatiblePeriod W M) :
    (Law.prime L h).mean M (fun i => (W.eval i:ℂ)) =
      ((L.Q.totient:ℂ) / L.Q) * (W.main L:ℂ) := by
  rw [← complete_zero hM,complete_poly h hM hw,coeff_zero]

end
end Goldbach.Weights
