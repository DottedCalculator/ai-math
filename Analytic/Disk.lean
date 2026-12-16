import OAI.NumberTheory.Beal.PrimeEstimate.Disk
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From polynomial growth to a uniform bound on a zero-free strip

We need a power saving for very small moduli, not the sharp logarithmic
factors in §4. Use a fixed disk to the right of 1/2 and a fixed vertical
line to the left of 1. This loses some exponent but simplifies uniformity.
-/

namespace Goldbach.Analytic
open Complex Metric
noncomputable section

def leftLine : ℝ := 31/32
def rightLine : ℝ := 33/32

def height (q : ℕ) (t : ℝ) := ((q:ℝ)+2) * (|t|+2)

def center (t : ℝ) : ℂ := (rightLine:ℂ) + t * I

lemma height_ge (q : ℕ) (t : ℝ) : 1 ≤ height q t := by
  unfold height
  exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) q])
    (by linarith [abs_nonneg t])

lemma disk_region (t : ℝ) {z : ℂ} (hz : z ∈ ball (center t) (1/4)) :
    3/4 ≤ z.re ∧ ‖z‖ + 2 ≤ 4 * (|t|+2) := by
  have hd := mem_ball.mp hz
  rw [dist_eq_norm] at hd
  have h := re_le_norm (center t - z)
  rw [sub_re,norm_sub_rev] at h
  have hc : (center t).re = 33/32 := by simp [center,rightLine]
  have hn : ‖center t‖ ≤ 33/32 + |t| := by
    apply (norm_add_le _ _).trans
    simp [rightLine]
  constructor
  · linarith
  · linarith [norm_le_norm_sub_add z (center t), abs_nonneg t]

lemma within_disk {σ : ℝ} (t : ℝ) (hl : leftLine ≤ σ) (hr : σ ≤ rightLine) :
    dist ((σ:ℂ)+t*I) (center t) ≤ (1/4:ℝ)/4 := by
  rw [center,dist_add_right,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  unfold leftLine rightLine at *
  rw [abs_le]; constructor <;> linarith

/-- A log bound on the ratio on the disk gives square-root growth, more
than sufficient to make the Riesz integrand absolutely integrable. -/
theorem strip_log_bound {f : ℂ → ℂ} {t σ K V : ℝ}
    (hK : 1 ≤ K) (hV : 1 ≤ V)
    (hd : Differentiable ℂ f)
    (hz : ∀ z : ℂ, 1/2 < z.re → f z ≠ 0)
    (hu : ∀ z ∈ ball (center t) (1/4), ‖f z‖ ≤ K * V^2)
    (hbase : 1 / (K * V) ≤ ‖f (center t)‖)
    (hl : leftLine ≤ σ) (hr : σ ≤ rightLine) :
    ‖logDeriv f ((σ:ℂ) + t*I)‖ ≤ (64 * (2 * Real.log K + 7)) * Real.sqrt V := by
  have hk : 0 < K := by linarith
  have hv : 0 < V := by linarith
  let L := 2 * Real.log K + 3 * Real.log V + 1
  have hL : 0 < L := by
    unfold L; linarith [Real.log_nonneg hK,Real.log_nonneg hV]
  have eL : K^2 * V^3 ≤ Real.exp L := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
    unfold L
    linarith
  have hh : ∀ z ∈ ball (center t) (1/4), ‖f z‖ ≤ Real.exp L * ‖f (center t)‖ := by
    intro z h
    apply (hu z h).trans
    calc
      _ = K^2 * V^3 * (1 / (K*V)) := by field_simp
      _ ≤ _ := mul_le_mul eL hbase (by positivity) (by positivity)
  have hn := OAI.NumberTheory.Beal.PrimeEstimate.disk_free (by norm_num : (0:ℝ)<1/4)
    hL hd.differentiableOn (fun z h => hz z (by linarith [(disk_region t h).1]))
    hh (within_disk t hl hr)
  have hlog : Real.log V ≤ 2 * Real.sqrt V := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hv)
    rw [Real.log_sqrt hv.le] at h
    linarith
  have h1 : 1 ≤ Real.sqrt V := Real.one_le_sqrt.mpr hV
  apply hn.trans
  dsimp [L]
  nlinarith [Real.log_nonneg hK]

end
end Goldbach.Analytic
