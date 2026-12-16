import Analytic.Weights.Setup
import Goldbach.Weights.RowGeometry

/-! # Estimates for the weight restricted to the actual interval of starts -/
namespace Goldbach.Weights
open Finset Real _root_.Goldbach.Fourier
noncomputable section

def len (l h : ℕ) := (h:ℝ) - l

variable {D : Design} {X Z V : ℝ} {Q l h : ℕ}
  {I J : Finset ℕ} {r : Flag → ℕ}

structure Long (X : ℝ) (Q l h : ℕ) : Prop where
  ord : l ≤ h
  length : X/(200*Q) ≤ len l h

namespace Setup
variable (H : Setup D X Z V Q)
include H

lemma len_pos (hL : Long X Q l h) : 0 < len l h :=
  lt_of_lt_of_le (div_pos H.X_pos (mul_pos (by norm_num) (by exact_mod_cast H.qpos))) hL.length

lemma len_lower (hL : Long X Q l h) : Z^127 ≤ len l h := by
  have hz := H.Z_pos
  apply le_trans _ hL.length
  rw [le_div_iff₀ (by have := H.qpos; positivity)]
  calc
    _ ≤ Z^127 * (200*Z) := by gcongr; exact H.qle
    _ = 200 * Z^128 := by ring
    _ ≤ X := by linarith [H.height,pow_pos hz 128]

lemma integer_error (hL : Long X Q l h) :
    D.sumLimit * (4 * D.modLimit) ≤ len l h * (1 / D.x ^ 20) := by
  have hx := H.x_pos
  have hz := H.Z_pos
  have hZ := H.margin.z
  rw [←mul_div_assoc, mul_one,le_div_iff₀ (by positivity)]
  calc
    _ ≤ Z * (4 * Z) * Z^20 := by
      have hm := Setup.mod_pos (D:=D)
      have hc := Setup.cost_pos (D:=D)
      gcongr
      · exact H.cost_le
      · exact H.mod_le
      · exact H.x_le
    _ = 4 * Z^22 := by ring
    _ ≤ Z * Z^22 := by gcongr; linarith
    _ = Z^23 := by ring
    _ ≤ _ := (H.margin.pow_le (by decide)).trans (H.len_lower hL)

lemma frequency_error (hL : Long X Q l h) {s : ℚ} (hs : (s.den:ℝ) ≤ Z^32) :
    D.sumLimit * (4 * D.modLimit * s.den) ≤ len l h * (s.den:ℝ)^(-(4/5:ℝ)) := by
  have hz := H.Z_pos
  have hZ := H.margin.z
  have hs1 : 1 ≤ (s.den:ℝ) := by exact_mod_cast s.den_pos
  have hs0 : 0 < (s.den:ℝ) := by linarith
  have hpow : 1/(s.den:ℝ) ≤ (s.den:ℝ)^(-(4/5:ℝ)) := by
    simpa [Real.rpow_neg hs0.le] using Real.rpow_le_rpow_of_exponent_le hs1
      (show -(1:ℝ) ≤ -(4/5:ℝ) by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left hpow (H.len_pos hL).le)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ hs0]
  calc
    _ ≤ Z * (4 * Z * Z^32) * Z^32 := by
      have hm := Setup.mod_pos (D:=D)
      have hc := Setup.cost_pos (D:=D)
      gcongr <;> first | exact H.cost_le | exact H.mod_le
    _ = 4 * Z^66 := by ring
    _ ≤ Z * Z^66 := by gcongr; linarith
    _ = Z^67 := by ring
    _ ≤ _ := (H.margin.pow_le (by decide)).trans (H.len_lower hL)

lemma prime_error (hL : Long X Q l h) :
    D.sumLimit * (2 * X^(127/128:ℝ)) ≤ len l h := by
  have hz := H.Z_pos
  have hx := H.X_pos
  have hZ := H.margin.z
  apply le_trans _ hL.length
  calc
    _ ≤ Z * (2 * (X/Z^128)) := by
      gcongr; exact H.cost_le; exact H.margin.saving
    _ = (2*X)/Z^127 := by field_simp
    _ ≤ X/(200*Q) := by
      have hq := H.qpos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h₁ : 400 * Q ≤ Z^127 := by
        have hv : 400 ≤ Z^2 := by nlinarith
        exact (mul_le_mul hv H.qle (by positivity) (by positivity)).trans
          (by rw [←pow_succ]; exact H.margin.pow_le (by decide))
      linarith only [mul_le_mul_of_nonneg_right h₁ hx.le]

lemma total_weight (hL : Long X Q l h) (hd : Disjoint I J)
    (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) (hw : D.Works I J r .ordinary) :
    len l h * D.normal I J / 6 ≤ ∑ t ∈ Ioc l h, D.weight I J r t ∧
    (∑ t ∈ Ioc l h, D.weight I J r t) ≤ 3 * (len l h * D.normal I J) := by
  have he := (D.weight_expansion hi hj r).int_transfer D.env.primes.pos
    (Setup.mod_pos.le) hL.ord
  have h := (abs_le.mp (he.trans (H.integer_error hL)))
  obtain ⟨hl,hu⟩ := D.weight_mean hd hi hj hw
  have hn := H.len_pos hL
  have hsmall : 1/D.x^20 ≤ D.normal I J/100 := by
    have h1 := pow_le_pow_right₀ D.env.pos (show 1 ≤ 20 by decide)
    rw [pow_one] at h1
    have h₂ : 100 ≤ D.x^20 := by linarith [H.huge]
    exact (one_div_le_one_div_of_le (by norm_num) h₂).trans
      (div_le_div_of_nonneg_right (D.normal_ge ..) (by norm_num))
  unfold len at *
  constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_left hl hn.le,
    mul_le_mul_of_nonneg_left hu hn.le,mul_le_mul_of_nonneg_left hsmall hn.le,
    mul_pos hn (D.normal_pos I J)]

lemma missed_weight (hL : Long X Q l h) (hd : Disjoint I J)
    (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) (hw : D.Works I J r .ordinary) (i : ℕ) :
    (∑ t ∈ Ioc l h, D.missed I J r i t) ≤
      5 * (1/D.x^20) * (len l h * D.normal I J) := by
  have he := (D.missed_expansion hi hj r i).int_transfer D.env.primes.pos
    Setup.mod_pos.le hL.ord
  have hh := (abs_le.mp (he.trans (H.integer_error hL))).2
  have hm := (abs_le.mp (D.miss_mean hd hi hj hw i)).2
  have hl := H.len_pos hL
  have hn : 0 ≤ len l h * (1/D.x^20) := by positivity
  unfold len at *
  linarith only [hh,mul_le_mul_of_nonneg_left hm hl.le,
    mul_le_mul_of_nonneg_left (D.normal_ge I J) hn]

lemma weight_wave (hL : Long X Q l h) (hd : Disjoint I J)
    (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) (hw : D.Works I J r .ordinary)
    (s : ℚ) (hs : (s.den:ℝ) ≤ Z^32) :
    ‖twistedSum (D.weight I J r) l h s‖ ≤
      3 * (len l h * D.normal I J) * (s.den:ℝ)^(-(4/5:ℝ)) := by
  have he := ((D.weight_expansion hi hj r).transfer D.env.primes.pos Setup.mod_pos.le hL.ord s).trans
    (H.frequency_error hL hs)
  have ht := D.weight_decay hd hi hj hw s (fun _ _ => trivial)
  have hl := H.len_pos hL
  have hn : 0 ≤ len l h * (s.den:ℝ)^(-(4/5:ℝ)) := by positivity
  have hx := norm_le_norm_sub_add (twistedSum (D.weight I J r) l h s)
    (((h:ℂ)-l) * complete .ordinary (period D.P) (D.weight I J r) s)
  unfold len at hl
  rw [norm_mul,←Complex.ofReal_natCast h,←Complex.ofReal_natCast l,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at hx
  unfold len at *
  push_cast at hx
  linarith only [hx,he,mul_le_mul_of_nonneg_left ht hl.le,mul_le_mul_of_nonneg_left (D.normal_ge I J) hn]

end Setup
end
end Goldbach.Weights
