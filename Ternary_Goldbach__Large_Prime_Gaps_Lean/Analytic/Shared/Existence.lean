import Analytic.Shared.Sieve

/-! # The same concrete design also meets the two refined energy bounds -/
namespace Goldbach.Shared
open Real Filter Asymptotics Finset Weights _root_.Goldbach.Fourier
noncomputable section

def threshold (X : ℝ) := X ^ (1/65536:ℝ)
def loss (X : ℝ) := 1/(threshold X)^2

lemma threshold_top : Tendsto threshold atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/65536)

lemma threshold_eq {X : ℝ} (hx : 0 < X) : threshold X ^ 4 = scale X := by
  rw [threshold,scale,←Real.rpow_mul_natCast hx.le]
  norm_num

lemma loss_pos {X : ℝ} (hx : 0 < X) : 0 < loss X := by
  unfold loss threshold; positivity

lemma loss_le {X : ℝ} (hx : 1 ≤ X) : loss X ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/65536))) |>.trans_eq (by norm_num)

lemma cap_scale {L : ℝ → ℝ} (hl : L =o[atTop] log) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ X : ℝ in atTop, exp (L X)/X * (k:ℝ)^3 / loss X ≤ scale X / X := by
  have h : (fun X => L X + log ((k:ℝ)^3)) =o[atTop] log :=
    hl.add (isLittleO_const_left.mpr (Or.inr normLogTop))
  filter_upwards [h.bound (show (0:ℝ)<1/65536 by norm_num),eventually_gt_atTop (1:ℝ)]
    with X hh hx
  have hx0 : 0 < X := by linarith
  have hz : 1 ≤ threshold X := one_le_rpow hx.le (by norm_num)
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos (log_pos hx)] at hh
  have he : exp (L X) * (k:ℝ)^3 ≤ threshold X := by
    rw [threshold,rpow_def_of_pos hx0,←exp_log (by positivity : 0 < (k:ℝ)^3),←exp_add,
      exp_le_exp]
    linarith [le_abs_self (L X+log ((k:ℝ)^3))]
  rw [←threshold_eq hx0,loss,one_div,div_inv_eq_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hx0.le
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
    (by rw [←pow_succ']; exact pow_le_pow_right₀ hz (by decide))

lemma tiny_eventually (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, scale X / X * scale X^16 ≤ tolerance k := by
  have ht : Tendsto scale atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16384)
  filter_upwards [margins_eventually,ht.eventually (eventually_ge_atTop (1/tolerance k))]
    with X M hx
  have hZ := M.Zpos
  have h := M.Xpos
  have he : 1/scale X ≤ tolerance k := by
    rw [div_le_iff₀ hZ]
    linarith [(div_le_iff₀ (tolerance_pos k)).mp hx]
  apply le_trans _ he
  rw [div_mul_eq_mul_div,div_le_div_iff₀ h hZ,one_mul]
  convert M.pow_le_X (show 18 ≤ 256 by decide) using 1
  ring

def Supplies : Prop :=
  ∃ (k : ℕ) (L : ℝ → ℝ), 2 ≤ k ∧ L =o[atTop] log ∧
    ∀ᶠ X : ℝ in atTop, ∀ A : ℕ, 0 < A → (A:ℝ) ≤ H X →
      ∃ D : Design, D.k = k ∧ D.h = ⌊shiftFraction*log X⌋₊ ∧
        Control D X (scale X) ∧
        Setup D X (scale X) (exp (L X)) (wheel (log X) A)

theorem supplies : Supplies := by
  obtain ⟨k,L,hk,hL,designs⟩ := tuned_designs 0
  refine ⟨k,L,hk,hL,?_⟩
  filter_upwards [designs,diff_control k (tolerance_pos k),tiny_eventually k]
    with X hs hdiff htiny A hA ha
  obtain ⟨D,he,he',T,H⟩ := hs A hA ha
  have hr : 4 ≤ log X := by linarith [H.huge,H.logX]
  refine ⟨D,he,he',⟨?_,?_,?_⟩,H⟩
  · rw [T.high]
    exact row_control T.ambient hr T.harmonic _
  · rw [T.high,he,H.logX]
    exact hdiff D.P T.ambient
  rwa [he]

end
end Goldbach.Shared
