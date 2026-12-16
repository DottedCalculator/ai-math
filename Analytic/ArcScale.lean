import Analytic.Phase

/-! # A fixed hierarchy of power margins for the Fourier transference step -/
namespace Goldbach.Fourier
open Filter Real OAI.Problem337
noncomputable section

def scale (X : ℝ) := X^(1/16384:ℝ)
def radius (X Z : ℝ) := Z^68/X
def maxDen (Z : ℝ) := ⌊Z^16⌋₊
def depth (X Z : ℝ) := ⌊X/Z^64⌋₊

/-- All arguments using this record are finite, with no asymptotic notation. -/
structure Margins (X Z : ℝ) : Prop where
  x : 4 ≤ X
  z : 100 ≤ Z
  small : Z^256 ≤ X
  power : X^(4/5:ℝ) ≤ X / Z^7
  ap : Z^32 ≤ X^(1/256:ℝ)
  saving : X^(127/128:ℝ) ≤ X/Z^128
  logs : 16200 * (log X)^4 ≤ Z
  loglow : 1 ≤ log X
  vaughan : ∀ n : ℕ, X/5 ≤ n → ∀ (α : ℝ) (a : ℤ) (q : ℕ), 0 < q →
    IsCoprime a (q:ℤ) → |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 → q ≤ n →
    ‖Vaughan.weightedSum (Finset.Ioc 0 n) (fun m => wave α m) ArithmeticFunction.vonMangoldt‖ ≤
      16200 * (Real.log n)^4 * Vaughan.approximationEnvelope n q

theorem margins_eventually : ∀ᶠ X : ℝ in atTop, Margins X (scale X) := by
  have hs : Tendsto scale atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16384)
  obtain ⟨n,hn⟩ := eventually_atTop.1 Vaughan.eventually_vonMangoldt_sum_log_bound
  filter_upwards [eventually_ge_atTop (4:ℝ),hs.eventually (eventually_ge_atTop 100),
    (isLittleO_log_rpow_rpow_atTop 4 (show (0:ℝ)<1/16384 by norm_num)).bound
      (show (0:ℝ)<1/16200 by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop (5*(n:ℝ))]
    with X hx hz hlog hl hv
  have hx' : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have sc (i : ℕ) : scale X ^ i = X^((1/16384:ℝ)*i) :=
    (Real.rpow_mul_natCast hx0.le _ _).symm
  refine ⟨hx,hz,?_,?_,?_,?_,?_,hl,?_⟩
  · rw [sc]
    exact (Real.rpow_le_rpow_of_exponent_le hx' (show (1/16384:ℝ)*(↑(256:ℕ)) ≤ 1 by
      norm_num)).trans_eq (rpow_one _)
  · rw [sc]
    conv_rhs => lhs; rw [← Real.rpow_one X]
    rw [← Real.rpow_sub hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)
  · rw [sc]; exact Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)
  · rw [sc]
    conv_rhs => lhs; rw [← Real.rpow_one X]
    rw [← Real.rpow_sub hx0]; norm_num
  · have hl' : 0 < Real.log X := by linarith
    rw [norm_eq_abs,norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ X^(1/16384:ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ Real.log X ^ (4:ℝ))] at hlog
    norm_num at hlog
    unfold scale
    linarith
  intro m hm
  exact hn m (by exact_mod_cast (show (n:ℝ) ≤ m by linarith))

namespace Margins

variable {X Z : ℝ} (M : Margins X Z)

include M
lemma Xpos : 0 < X := by linarith [M.x]
lemma Zpos : 0 < Z := by linarith [M.z]
lemma Z1 : 1 ≤ Z := by linarith [M.z]

lemma pow_le {a b : ℕ} (h : a ≤ b) : Z^a ≤ Z^b := pow_le_pow_right₀ M.Z1 h
lemma pow_le_X {a : ℕ} (h : a ≤ 256) : Z^a ≤ X := (M.pow_le h).trans M.small

lemma log_le : log X ≤ Z := by
  have hh : log X ^ 1 ≤ log X ^ 4 := pow_le_pow_right₀ M.loglow (by decide)
  rw [pow_one] at hh
  linarith [M.logs,M.loglow]

lemma depth_pos : 0 < depth X Z :=
  Nat.floor_pos.mpr ((one_le_div (pow_pos M.Zpos 64)).mpr (M.pow_le_X (by decide)))

lemma depth_upper : (depth X Z:ℝ) ≤ X/Z^64 :=
  Nat.floor_le (div_nonneg M.Xpos.le (pow_nonneg M.Zpos.le _))

lemma depth_lower : X ≤ 2 * (depth X Z:ℝ) * Z^64 := by
  have h1 : (1:ℝ) ≤ depth X Z := by exact_mod_cast M.depth_pos
  apply (div_le_iff₀ (pow_pos M.Zpos 64)).mp
  have h2 : X/Z^64 < (depth X Z:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma radius_pos : 0 < radius X Z := div_pos (pow_pos M.Zpos _) M.Xpos

lemma shift_radius {Q : ℕ} (hQ : (Q:ℝ) ≤ Z) :
    (Q:ℝ) / depth X Z ≤ radius X Z := by
  have hD : (0:ℝ) < depth X Z := by exact_mod_cast M.depth_pos
  rw [radius,div_le_div_iff₀ hD M.Xpos]
  have hz := M.Zpos
  calc
    _ ≤ Z * (2 * (depth X Z:ℝ) * Z^64) := mul_le_mul hQ M.depth_lower M.Xpos.le hz.le
    _ = 2 * Z^65 * depth X Z := by ring
    _ ≤ Z^3 * Z^65 * depth X Z := by
      have h3 : 2 ≤ Z^3 := by
        have h := M.pow_le (show 1 ≤ 3 by decide)
        rw [pow_one] at h; linarith [M.z]
      gcongr
    _ = _ := by ring

lemma separated : 2 * radius X Z < 1 / (Z^16 * Z^16) := by
  have hz := M.Zpos
  rw [radius,← mul_div_assoc,div_lt_div_iff₀ M.Xpos (by positivity)]
  calc
    _ = 2*Z^100 := by ring
    _ < Z*Z^100 := by gcongr; linarith [M.z]
    _ = Z^101 := by ring
    _ ≤ _ := by rw [one_mul]; exact M.pow_le_X (by decide)

end Margins
end
end Goldbach.Fourier
