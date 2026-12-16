import Analytic.Triple.Buckets
import Analytic.Triple.Grid

/-!
# A cubic restriction estimate

At level t^(-28) the number of large coefficients is O(t^83).
Since 83 < 3·28, the remaining dyadic series has a summable
geometric bound. Below the range of the Gram estimate we finish
using ordinary Parseval and the cap on an atom.
-/
namespace Goldbach.Triple
open Finset Real
noncomputable section

def level (t : ℕ) : ℝ := 1/(t:ℝ)^28

def spectrum (m : ℕ) (f : Signal) (t : ℕ) :=
  (range m).filter (fun i => level t < ‖hat m f i‖)

def tail (m : ℕ) (f : Signal) (t : ℕ) :=
  ∑ i ∈ range m with ‖hat m f i‖ ≤ level t, ‖hat m f i‖^3

def tailBound (C : ℝ) := 2^84*budget C

structure Envelope (m : ℕ) (V : ℝ) (μ : Signal) : Prop extends Bounded m μ where
  period : 0 < m
  cap : ∀ n ∈ range m, μ n ≤ V/m
  margin : 2*V^256 ≤ m
  high : ∀ t : ℕ, 4 ≤ t → (t:ℝ) ≤ V →
    ∀ i ∈ range m, ∀ j ∈ range m, Major m t i j ‖ft m μ (joinFreq m i j)‖

structure Restricted (m t : ℕ) (C : ℝ) (f : Signal) : Prop extends Bounded m f where
  large : ((spectrum m f t).card:ℝ) ≤ budget C * t^83
  small : tail m f t ≤ tailBound C / t

variable {m t : ℕ} {C V : ℝ} {f μ : Signal}

lemma level_nn (t : ℕ) : 0 ≤ level t := by unfold level; positivity

lemma tailBound_big (hc : Arithmetic C) : 6 ≤ tailBound C := by
  unfold tailBound
  linarith [budget_big hc]

lemma Envelope.large (h : Envelope m V μ) (hc : Arithmetic C)
    (hf : ∀ x ∈ range m, 0 ≤ f x ∧ f x ≤ μ x)
    (ht : 4 ≤ t) (hv : (t:ℝ) ≤ V) :
    ((spectrum m f t).card:ℝ) ≤ budget C*t^83 := by
  have hm : 2*t^256 ≤ m := by
    exact_mod_cast (show 2*(t:ℝ)^256 ≤ m from
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 256)
        (by norm_num : (0:ℝ) ≤ 2)).trans h.margin)
  have hb := gram_bound h.toBounded hf (level_nn t) (spectrum m f t)
    (fun i hi => (mem_filter.mp hi).2.le)
  exact cardinal hm ht hc _ _ (fun i hi j hj =>
    h.high t ht hv i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) hb

lemma crude_tail (_h : ∀ i ∈ range m, 0 ≤ f i)
    (hs : (∑ i ∈ range m, ‖hat m f i‖^2) ≤ 3*V) (hv : V < (↑(2*t:ℕ):ℝ))
    (ht : 4 ≤ t) : tail m f t ≤ 6/t := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have ht0 : 0 < (t:ℝ) := by linarith
  have h1 : (t:ℝ)^2 ≤ (t:ℝ)^28 := pow_le_pow_right₀ ht' (by decide)
  have h2 : 3*V ≤ 6*(t:ℝ) := by push_cast at hv; linarith
  calc
    _ ≤ ∑ i ∈ range m, ‖hat m f i‖^2 * level t := by
      rw [tail,sum_filter]
      apply sum_le_sum
      intro i _
      split
      · next hi =>
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
      exact mul_nonneg (sq_nonneg _) (level_nn _)
    _ ≤ 6*t * level t := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hs.trans h2) (level_nn _)
    _ ≤ _ := by
      rw [level,mul_one_div,div_le_div_iff₀ (by positivity) ht0]
      linarith only [h1]

lemma split_tail (m t : ℕ) (f : Signal) :
    tail m f t ≤ ((spectrum m f (2*t)).card:ℝ) * level t ^ 3 + tail m f (2*t) := by
  rw [←nsmul_eq_mul,←sum_const,spectrum,tail,tail,sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hnn := norm_nonneg (hat m f i)
  have h₀ := level_nn t
  by_cases h : ‖hat m f i‖ ≤ level t
  · rw [ite_eq_left h]
    by_cases h' : ‖hat m f i‖ ≤ level (2*t)
    · rw [ite_eq_right (not_lt.mpr h'),ite_eq_left h',zero_add]
    rw [ite_eq_left (lt_of_not_ge h'),ite_eq_right h',add_zero]
    exact pow_le_pow_left₀ hnn h _
  rw [ite_eq_right h]
  split_ifs <;> positivity

theorem Envelope.tail_estimate {t : ℕ} (h : Envelope m V μ) (hc : Arithmetic C)
    (hf : ∀ x ∈ range m, 0 ≤ f x ∧ f x ≤ μ x)
    (ht : 4 ≤ t) (hv : (t:ℝ) ≤ V) : tail m f t ≤ tailBound C / t := by
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  by_cases hu : (↑(2*t:ℕ):ℝ) ≤ V
  · have ht2 : 4 ≤ 2*t := by omega
    have ih := h.tail_estimate (t:=2*t) hc hf ht2 hu
    apply (split_tail m t f).trans
    apply (add_le_add (mul_le_mul_of_nonneg_right (h.large hc hf ht2 hu)
      (pow_nonneg (level_nn t) 3)) ih).trans_eq
    rw [level,tailBound]
    push_cast
    field_simp
    ring
  have hv' := ht0.trans_le hv
  have hs := (h.toBounded.mono hf).energy h.period hv'.le
    (fun i hi => (hf _ hi).2.trans (h.cap _ hi))
  exact (crude_tail (fun _ hi => (hf _ hi).1) hs (lt_of_not_ge hu) ht).trans
    (div_le_div_of_nonneg_right (tailBound_big hc) ht0.le)
termination_by ⌊V⌋₊ - t
decreasing_by
  have hh : 2*t ≤ ⌊V⌋₊ := Nat.le_floor hu
  omega

theorem Envelope.restrict (h : Envelope m V μ) (hc : Arithmetic C)
    (hf : ∀ x ∈ range m, 0 ≤ f x ∧ f x ≤ μ x)
    (ht : 4 ≤ t) (hv : (t:ℝ) ≤ V) : Restricted m t C f :=
  ⟨h.toBounded.mono hf,h.large hc hf ht hv,h.tail_estimate hc hf ht hv⟩

end
end Goldbach.Triple
