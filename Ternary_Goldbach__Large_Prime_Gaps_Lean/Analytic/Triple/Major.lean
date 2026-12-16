import Analytic.Triple.Normalize
import Analytic.Triple.Restriction

/-! # From the arc estimates to the grid restriction bound -/
namespace Goldbach.Triple
open Finset Real _root_.Goldbach.Fourier
noncomputable section

variable {X Z α s : ℝ} {m w i j t : ℕ} {r : ℚ} {f : Signal} {c : ℚ → ℂ}

lemma half_arc (M : Margins X Z) : radius X Z < 1/2 := by
  have hh : 1 ≤ Z^16 := one_le_pow₀ M.Z1
  have hl : 1 ≤ Z^16 * Z^16 := one_le_mul_of_one_le_of_one_le hh hh
  have he : 1/(Z^16 * Z^16) ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
  linarith [M.separated]

lemma geom_close (M : Margins X Z) (w : ℕ) (l : ℤ) (h : |α-l| < radius X Z) :
    ‖geom 0 w α‖ * |α-l| ≤ 1 := by
  by_cases h0 : |α-l| = 0
  · rw [h0,mul_zero]; norm_num
  have hpos := (abs_nonneg _).lt_of_ne (Ne.symm h0)
  rw [←le_div_iff₀ hpos]
  apply geom_le hpos
  intro z
  by_contra! hh
  have h₁ := abs_lt.mp (hh.trans (h.trans (half_arc M)))
  have h₂ := abs_lt.mp (h.trans (half_arc M))
  have hz : z < l + 1 := by exact_mod_cast (show (z:ℝ) < l+1 by linarith)
  have hl : l < z + 1 := by exact_mod_cast (show (l:ℝ) < z+1 by linarith)
  rw [show l=z by omega] at hh
  exact lt_irrefl _ hh

lemma geom_decay (M : Margins X Z) (hw : w < m) (l : ℤ)
    (h : |joinFreq m i j-r-l| < radius X Z) :
    (1+|error m i j (r+l)|) * ‖geom 0 w (joinFreq m i j-r)‖ ≤ 2*m := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : error m i j (r+l) = m*(joinFreq m i j-r-l) := by
    unfold error joinFreq
    push_cast
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos hm]
  have h₁ := (geom_size w (joinFreq m i j-r)).trans (Nat.cast_le.mpr hw.le)
  have h₂ := mul_le_mul_of_nonneg_right (geom_close M w l h) hm.le
  linarith only [h₁,h₂]

lemma center_size (M : Margins X Z) (hi : i < m) (hj : j < m) (l : ℤ)
    (h : |joinFreq m i j-r-l| < radius X Z) :
    -2 ≤ r+l ∧ r+l ≤ 2 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hi' : (i:ℝ) < m := by exact_mod_cast hi
  have hj' : (j:ℝ) < m := by exact_mod_cast hj
  have hf : -1 ≤ joinFreq m i j ∧ joinFreq m i j ≤ 1 := by
    rw [joinFreq,le_div_iff₀ hm,div_le_iff₀ hm]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨hl,hu⟩ := abs_lt.mp (h.trans (half_arc M))
  exact ⟨by exact_mod_cast (show -(2:ℝ) ≤ (r:ℝ)+l by linarith),
    by exact_mod_cast (show (r:ℝ)+l ≤ 2 by linarith)⟩

lemma pow_cut {d t : ℝ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    d^(-(15/16:ℝ)) ≤ 1 ∧
    (t^64 ≤ d → d^(-(15/16:ℝ)) ≤ 1/t^60) ∧
    (d ≤ t^64 → d^(-(15/16:ℝ)) ≤ t^4/d) := by
  have ht0 : 0 < t := by linarith
  have hd0 : 0 < d := by linarith
  refine ⟨rpow_le_one_of_one_le_of_nonpos hd (by norm_num),?_,?_⟩
  · intro h
    apply (rpow_le_rpow_of_nonpos (by positivity : 0 < t^64) h
      (by norm_num : -(15/16:ℝ) ≤ 0)).trans_eq
    rw [←rpow_natCast_mul ht0.le,show (↑(64:ℕ):ℝ)*(-(15/16:ℝ)) = -↑(60:ℕ) by norm_num,
      rpow_neg ht0.le,rpow_natCast,one_div]
  intro h
  rw [show -(15/16:ℝ) = 1/16-1 by norm_num,rpow_sub_one hd0.ne']
  apply div_le_div_of_nonneg_right _ hd0.le
  apply (rpow_le_rpow hd0.le h (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq
  rw [←rpow_natCast_mul ht0.le,show (↑(64:ℕ):ℝ)*(1/16) = ↑(4:ℕ) by norm_num,
    rpow_natCast]

lemma ticket (ht : 4 ≤ t) (r : ℚ) (hlo : -2 ≤ r) (hhi : r ≤ 2)
    {G u : ℝ} (hg : 0 ≤ G) (_hu : 0 ≤ u) (he : (1+|error m i j r|)*G ≤ 2)
    (h : u ≤ 1/(t:ℝ)^60 + 2 * (r.den:ℝ)^(-(15/16:ℝ))*G)
    (hg' : G ≤ 1) : Major m t i j u := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hd : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.den_pos
  obtain ⟨h₁,h₂,h₃⟩ := pow_cut hd ht'
  by_cases hd' : r.den ≤ t^64
  · by_cases herr : |error m i j r| < (t:ℝ)^64
    · right
      refine ⟨r,hlo,hhi,hd',herr,h.trans (add_le_add
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)) ?_)⟩
      have hc := h₃ (by exact_mod_cast hd')
      have hge : G ≤ 2/(1+|error m i j r|) :=
        (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
      calc
        _ ≤ 2 * ((t:ℝ)^4 / r.den) * (2/(1+|error m i j r|)) := by gcongr
        _ = 4 * (t:ℝ)^4 * (1/(1+|error m i j r|)) * (1/r.den) := by ring
        _ ≤ _ := by gcongr; norm_num
    left
    have hge : G ≤ 2/(t:ℝ)^60 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      apply le_trans _ he
      apply mul_le_mul_of_nonneg_right _ hg
      linarith [pow_le_pow_right₀ ht' (show 60 ≤ 64 by decide)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left h₁ zero_le_two) hge hg
      (by norm_num : (0:ℝ) ≤ 2*1)
    apply h.trans
    rw [noise]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,show 0 ≤ ((t:ℝ)^60)⁻¹ by positivity]
  left
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left (h₂ (by exact_mod_cast (le_of_not_ge hd')))
    (by norm_num : (0:ℝ) ≤ 2)) hg' hg (by positivity)
  apply h.trans
  rw [noise]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,show 0 ≤ ((t:ℝ)^60)⁻¹ by positivity]

lemma Approx.major (H : Approx X Z w f c) (M : Margins X Z) (hw : w < m)
    (hs : 1 ≤ s) (hk : ∀ r ∈ centers Z, ‖c r‖ ≤ 2*s * (r.den:ℝ)^(-(15/16:ℝ)))
    (herr : X/Z^4 ≤ m/Z) (ht : 4 ≤ t) (hZ : (t:ℝ)^60 ≤ Z)
    (hi : i ∈ range m) (hj : j ∈ range m) :
    Major m t i j ‖ft m (slice m w f s) (joinFreq m i j)‖ := by
  let α := joinFreq m i j
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hs0 : 0 < s := by linarith
  have hz := M.Zpos
  have hnorm : (X/Z^4)/(m*s) ≤ 1/(t:ℝ)^60 := by
    calc
      _ ≤ (m/Z)/(m*s) := div_le_div_of_nonneg_right herr (by positivity)
      _ = 1/(Z*s) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (hZ.trans (le_mul_of_one_le_right hz.le hs))
  rw [ft_slice hw,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_of_nonneg hs0.le]
  by_cases hf : Far X Z α
  · left
    exact (div_le_div_of_nonneg_right (H.away _ hf) (by positivity)).trans (hnorm.trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  unfold Far at hf
  push Not at hf
  obtain ⟨r,hr,l,hl⟩ := hf
  obtain ⟨hlo,hhi⟩ := center_size M (mem_range.mp hi) (mem_range.mp hj) (r:=r) l hl
  let G := ‖geom 0 w (α-r)‖ / (m:ℝ)
  have hg : 0 ≤ G := by unfold G; positivity
  have hg' : G ≤ 1 := (div_le_one hm).mpr ((geom_size _ _).trans (Nat.cast_le.mpr hw.le))
  have he : (1+|error m i j (r+l)|) * G ≤ 2 := by
    rw [show G = _ from rfl,←mul_div_assoc,div_le_iff₀ hm]
    exact geom_decay M hw l hl
  apply ticket ht _ hlo hhi hg (by positivity) he _ hg'
  rw [Rat.add_intCast_den]
  apply le_trans (div_le_div_of_nonneg_right
    (norm_le_norm_sub_add (transform w f α) (c r * geom 0 w (α-r))) (by positivity))
  rw [add_div,norm_mul]
  apply add_le_add ((div_le_div_of_nonneg_right (H.close _ _ hr l hl) (by positivity)).trans hnorm)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hk _ hr) (norm_nonneg _))
    (by positivity)).trans_eq
  unfold G
  field_simp

end
end Goldbach.Triple
