import Analytic.Weights.Completion
import Analytic.ArcScale
import Goldbach.Weights.Periodic
import Goldbach.Weights.Size

/-! # Interval and prime transfer for the divisor weights -/
namespace Goldbach.Weights
open Finset _root_.Goldbach.Fourier
noncomputable section

def twistedSum (f : ℕ → ℝ) (l h : ℕ) (r : ℚ) :=
  ∑ t ∈ Ioc l h, wave r t * (f t:ℂ)

variable {l h M : ℕ} {R B : ℝ} {f : ℕ → ℝ}

lemma cell_transfer {c : Cell} (hM : 0 < M) (hc : c.m ∣ M) (hl : l ≤ h) (r : ℚ) :
    ‖twistedSum c.indicator l h r - ((h:ℂ)-l) * complete .ordinary M c.indicator r‖ ≤
      4 * (c.m:ℝ)*r.den := by
  rw [complete_periodic (periodic_indicator c) hM hc,complete]
  have he : 4 * (c.m:ℝ) * r.den = 4 * (↑(c.m*r.den:ℕ):ℝ) := by push_cast; ring
  rw [he]
  apply ordinary_interval (Nat.mul_pos c.pos r.den_pos) _ _ hl
  · intro i j hij
    have h₁ := periodic_indicator c _ _ (hij.of_dvd (dvd_mul_right _ _))
    rw [h₁,wave,wave,e_modEq (dvd_mul_left ..) hij]
  intro i
  rw [norm_mul,wave,norm_e,one_mul]
  exact indicator_bound _ _

theorem Expansion.transfer (hw : Expansion M R B f) (hM : 0 < M)
    (hr : 0 ≤ R) (hl : l ≤ h) (r : ℚ) :
    ‖twistedSum f l h r - ((h:ℂ)-l) * complete .ordinary M f r‖ ≤ B * (4*R*r.den) := by
  obtain ⟨W,rfl,hcost,hs⟩ := hw
  have hts : twistedSum W.eval l h r =
      ∑ i ∈ W.I, (W.a i:ℂ) * twistedSum (W.cell i).indicator l h r := by
    unfold twistedSum
    simp only [SievePoly.eval,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring
  have hcs : complete .ordinary M W.eval r =
      ∑ i ∈ W.I, (W.a i:ℂ) * complete .ordinary M (W.cell i).indicator r := by
    change complete _ _ (fun t => ∑ i ∈ W.I, W.a i * (W.cell i).indicator t) _ = _
    rw [complete_sum]
    exact sum_congr rfl fun i _ => complete_mul .. 
  rw [hts,hcs,mul_sum,←sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_right hcost (show 0 ≤ 4*R*r.den by positivity))
  rw [SievePoly.cost,sum_mul]
  apply norm_sum_le_of_le
  intro i hi
  rw [mul_left_comm ((h:ℂ)-l),←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (cell_transfer hM (hs _ hi).1 hl r).trans
  have := (hs _ hi).2
  gcongr

def realMean (w : Law) (m : ℕ) (f : ℕ → ℝ) := (∑ i ∈ w.region m, f i) / (w.region m).card

lemma mean_cast (w : Law) (m : ℕ) (f : ℕ → ℝ) :
    w.mean m (fun i => (f i:ℂ)) = (realMean w m f:ℂ) := by
  simp [Law.mean,realMean]

theorem Expansion.int_transfer (hw : Expansion M R B f) (hM : 0 < M)
    (hr : 0 ≤ R) (hl : l ≤ h) :
    |(∑ i ∈ Ioc l h, f i) - ((h:ℝ)-l)*realMean .ordinary M f| ≤ B * (4*R) := by
  have he := hw.transfer hM hr hl 0
  simp only [twistedSum,wave,Rat.cast_zero,zero_mul,e0,one_mul,←Complex.ofReal_sum,
    complete_zero hM,mean_cast,Rat.den_zero,Nat.cast_one,mul_one] at he
  rw [← Complex.ofReal_natCast h,← Complex.ofReal_natCast l,←Complex.ofReal_sub,
    ←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

lemma main_real {L : Line} {W : SievePoly} (h : L.A.Coprime L.Q)
    (hM : 0 < M) (hw : CompatiblePeriod W M) :
    W.main L = ((L.Q:ℝ)/L.Q.totient) * realMean (.prime L h) M W.eval := by
  have he := complete_mean h hM hw
  rw [mean_cast] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,Complex.ofReal_natCast, he]
  have h₁ : (L.Q:ℂ) ≠ 0 := by exact_mod_cast L.pos.ne'
  have h₂ : (L.Q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr L.pos).ne'
  field_simp

theorem Expansion.prime_transfer {X : ℝ} (hw : Expansion M R B f) (hM : 0 < M)
    (hap : APAt X) {P : Line} (hp : P.A.Coprime P.Q) (hx : 0 < X)
    (hlo : P.Q * R ≤ (P.val l:ℝ)) (hu : P.Q * R ≤ X^(1/256:ℝ))
    (hhi : (P.val h:ℝ) ≤ X) (hl : l ≤ h) :
    |(∑ i ∈ Ioc l h, f i * theta (P.val i)) -
      ((h:ℝ)-l)*(((P.Q:ℝ)/P.Q.totient) * realMean (.prime P hp) M f)| ≤
        B * (2 * X^(127/128:ℝ)) := by
  obtain ⟨W,rfl,hc,hs⟩ := hw
  have he : |(∑ i ∈ Ioc l h, W.eval i * theta (P.val i)) -
      ((h:ℝ)-l)* W.main P| ≤ W.cost * (2 * X^(127/128:ℝ)) := by
    apply le_trans (b := ∑ i ∈ W.I, |W.a i| * (2 * X^(127/128:ℝ))) _ (sum_mul ..).symm.le
    unfold SievePoly.eval SievePoly.main
    simp only [sum_mul]
    conv_lhs => arg 1; lhs; rw [sum_comm]
    rw [mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i hi
    have hsize : (↑(P.Q * (W.cell i).m):ℝ) ≤ P.Q * R := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (hs _ hi).2 (by positivity)
    have hei := Line.prime_prefix (P:=P) (c:=W.cell i) hap (hsize.trans hu)
      (Nat.cast_le.mp (hsize.trans hlo)) hhi hl
    simp only [mul_assoc,←mul_sum]
    rw [mul_left_comm ((h:ℝ)-l),←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left hei (abs_nonneg _)
  rw [main_real hp hM (fun i h => (hs i h).1)] at he
  exact he.trans (mul_le_mul_of_nonneg_right hc (by positivity))

end
end Goldbach.Weights
