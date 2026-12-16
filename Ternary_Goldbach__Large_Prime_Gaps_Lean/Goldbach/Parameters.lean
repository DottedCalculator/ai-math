import Goldbach.Exceptional

/-! # An elementary choice of pre-sieving scale

Here x = log X. We need a subpower modulus with log u comparable to log x,
but not the sharper loss in Corollary 29. Thus u = floor(x / log² x) works.
-/
namespace Goldbach
open Real Filter Asymptotics
noncomputable section

def span (x : ℝ) := x * log x ^ 2 * log (log (log x)) / log (log x) ^ 2
def screen (x : ℝ) : ℕ := ⌊x / log x ^ 2⌋₊
def wheel (x : ℝ) (D : ℕ) := D * primorial (screen x)

lemma span_log (X : ℝ) : span (log X) = H X := rfl

lemma screen_pos {x : ℝ} (hx : 0 < x) (h : 2 * log x ^ 2 ≤ x)
    (hl : 0 < log x) : 0 < screen x := by
  apply Nat.floor_pos.mpr
  exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)

lemma screen_lower {x : ℝ} (h : 2 * log x ^ 2 ≤ x) (hl : 0 < log x) :
    x / (2 * log x ^ 2) ≤ (screen x:ℝ) := by
  have h' := (le_div_iff₀ (by positivity : 0 < log x ^ 2)).mpr h
  have he : x / (2 * log x ^ 2) = (x / log x ^ 2)/2 := by ring
  rw [he, screen]
  linarith [Nat.lt_floor_add_one (x / log x ^ 2)]

lemma screen_upper {x : ℝ} (hx : 0 ≤ x) : (screen x:ℝ) ≤ x / log x ^ 2 :=
  Nat.floor_le (by positivity)

lemma span_upper {x : ℝ} (hx : 0 ≤ x) (hl : 1 ≤ log (log x)) :
    span x ≤ x * log x ^ 2 := by
  unfold span
  rw [div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (log_le_self (by linarith)).trans (by nlinarith)

lemma span_lower {x δ : ℝ} (hx : 0 < x) (hl : 0 < log x)
    (hll : 0 < log (log x)) (hlll : 1 ≤ log (log (log x)))
    (h : log (log x)^2 ≤ δ * log x) : x ≤ δ * span x := by
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) hl
  rw [span, ←mul_div_assoc, le_div_iff₀ (by positivity)]
  have hl1 : 1 ≤ log x := le_of_lt (lt_of_sub_pos (hll.trans_le (log_le_sub_one_of_pos hl)))
  calc
    _ ≤ x * (δ * log x) := by gcongr
    _ ≤ x * (δ * log x^2) := by gcongr; nlinarith
    _ = δ * (x * log x^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hlll) hδ

lemma screen_log {x : ℝ} (hx : 0 < x) (hl : 12 ≤ log x)
    (hll : 8 * log (log x) ≤ log x) (h : 2 * log x ^ 2 ≤ x) :
    log x / 2 ≤ log (screen x) := by
  have hl0 : 0 < log x := by linarith
  have hlo := screen_lower h hl0
  apply le_trans _ (Real.log_le_log (by positivity) hlo)
  rw [Real.log_div hx.ne' (by positivity),Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma tendsto_screen : Tendsto (fun x : ℝ => (screen x:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 12),
    (isLittleO_pow_log_id_atTop (n := 2)).bound
      (by positivity : (0:ℝ)<1/(2*(|b|+1)))] with x hx hl hh
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),id_eq,norm_eq_abs,abs_of_pos hx,
    one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hh
  have h : 2 * log x ^ 2 ≤ x := by nlinarith [mul_nonneg (sq_nonneg (log x)) (abs_nonneg b)]
  apply le_trans _ (screen_lower h (by linarith))
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) (sq_nonneg (log x))]

lemma quotient_log {x : ℝ} {D : ℕ} (hx : 0 < x) (hl : 12 ≤ log x)
    (h : 2 * log x ^ 2 ≤ x) (hu : (D:ℝ) ≤ x * log x ^ 2) :
    log (↑(6*D / screen x):ℝ) ≤ 5 * log (log x) := by
  have hl0 : 0 < log x := by linarith
  have hll := log_nonneg (show 1 ≤ log x by linarith)
  by_cases hz : 6*D / screen x = 0
  · rw [hz,Nat.cast_zero,log_zero]; linarith
  have hpos : 0 < ((6*D / screen x:ℕ):ℝ) := by positivity
  have hb : ((6*D / screen x:ℕ):ℝ) ≤ log x ^ 5 := by
    calc
      _ ≤ ((6*D:ℕ):ℝ) / (screen x:ℝ) := Nat.cast_div_le
      _ ≤ (6*(x*log x^2)) / (x/(2*log x^2)) := by
        push_cast
        exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (screen_lower h hl0)
      _ = 12 * log x ^ 4 := by field_simp; ring
      _ ≤ _ := by rw [pow_succ _ 4,mul_comm]; gcongr
  simpa [log_pow] using log_le_log hpos hb

/-- Inputs used uniformly over all the frames at scale x. -/
structure SizeData (x : ℝ) (D : ℕ) : Prop where
  x_pos : 0 < x
  logs : 12 ≤ log x
  logs₂ : 1 ≤ log (log x)
  tiny : 2 * log x ^ 2 ≤ x
  small : 8 * log (log x) ≤ log x
  low : x ≤ D
  high : (D:ℝ) ≤ x * log x ^ 2

lemma size_data {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ D : ℕ, δ * span x ≤ D → (D:ℝ) ≤ span x → SizeData x D := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 12),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)).eventually
      (eventually_ge_atTop 1), (isLittleO_pow_log_id_atTop (n := 2)).bound
      (by norm_num : (0:ℝ)<1/2), tendsto_log_atTop.eventually
      (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/8)),
    tendsto_log_atTop.eventually ((isLittleO_pow_log_id_atTop (n := 2)).bound hd)]
    with x hx hl hll hlll h1 h2 h3 D hlo hhi
  change 1 ≤ log (log x) at hll
  change 1 ≤ log (log (log x)) at hlll
  have hl0 : 0 < log x := by linarith
  simp only [id_eq,norm_eq_abs,abs_of_pos hx,abs_of_pos hl0,abs_of_nonneg (sq_nonneg (log x)),abs_of_nonneg (sq_nonneg (log (log x))),
    abs_of_nonneg (show 0 ≤ log (log x) by linarith)] at h1 h2 h3
  exact ⟨hx,hl,hll,by linarith,by linarith,
    (span_lower hx hl0 (by linarith) hlll h3).trans hlo,hhi.trans (span_upper hx.le hll)⟩

namespace SizeData
variable {x : ℝ} {D : ℕ} (h : SizeData x D)
include h
lemma pos : 0 < D := Nat.cast_pos.mp (h.x_pos.trans_le h.low)
lemma log_pos : 0 < log x := lt_of_lt_of_le (by norm_num) h.logs
lemma screen_pos : 0 < screen x := Goldbach.screen_pos h.x_pos h.tiny h.log_pos
lemma log_screen : log x / 2 ≤ log (screen x) := screen_log h.x_pos h.logs h.small h.tiny
lemma quotient : log (↑(6*D / screen x):ℝ) ≤ 5 * log (log x) :=
  quotient_log h.x_pos h.logs h.tiny h.high
lemma log_D : log D ≤ 2*log x := by
  apply (log_le_log (h.x_pos.trans_le h.low) h.high).trans
  rw [log_mul h.x_pos.ne' (by have := h.log_pos; positivity),log_pow]
  push_cast
  linarith [h.small,h.logs]
end SizeData

end
end Goldbach
