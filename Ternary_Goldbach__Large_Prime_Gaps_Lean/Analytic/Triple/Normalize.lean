import Analytic.Triple.Arcs
import Analytic.Triple.Smoothing

/-! # A local Fourier main term on the grid -/
namespace Goldbach.Triple
open Finset Real Weights _root_.Goldbach.Fourier OAI.Problem337.MinorArc
noncomputable section

def slice (m w : ℕ) (f : Signal) (s : ℝ) : Signal :=
  fun x => if x ∈ Ioc 0 w then f x / ((m:ℝ)*s) else 0

def flat (m w : ℕ) := slice m w (fun _ => 1) 1

variable {X Z s δ A : ℝ} {m w v : ℕ} {f : Signal} {c : ℚ → ℂ}

lemma ft_slice (hw : w < m) (f : Signal) (s α : ℝ) :
    ft m (slice m w f s) α = transform w f α / ((m:ℂ)*s) := by
  have hs : Ioc 0 w ⊆ range m :=
    fun _ h => mem_range.mpr ((mem_Ioc.mp h).2.trans_lt hw)
  simp only [ft,slice,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,
    sum_ite_mem,inter_eq_right.mpr hs,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,transform,series,div_mul_eq_mul_div,sum_div]

lemma ft_flat (hw : w < m) (α : ℝ) :
    ft m (flat m w) α = geom 0 w α / (m:ℂ) := by
  rw [flat,ft_slice hw]
  simp [transform,series,geom]

lemma geom_size (w : ℕ) (α : ℝ) : ‖geom 0 w α‖ ≤ (w:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ Ioc 0 w, (1:ℝ) := norm_sum_le_of_le _ (fun _ _ => by rw [wave,norm_e])
    _ = _ := by simp

lemma radius_bound (M : Margins X Z) : 1/radius X Z ≤ X/Z^4 := by
  have hz := M.Zpos
  have hx := M.Xpos
  rw [radius,one_div,inv_div]
  exact div_le_div_of_nonneg_left hx.le (by positivity) (M.pow_le (by decide))

lemma center_zero (M : Margins X Z) : (0:ℚ) ∈ centers Z :=
  mem_normalizedCenters.mpr ⟨⟨le_rfl,zero_lt_one⟩,
    by simpa [maxDen] using (Nat.le_floor (show ((1:ℕ):ℝ) ≤ Z^16 by
      simpa using one_le_pow₀ (n:=16) M.Z1))⟩

lemma Approx.main_term (h : Approx X Z w f c) (M : Margins X Z) (hδ : 0 ≤ δ)
    (hs : 0 ≤ s) (hc : c 0 = (s:ℂ))
    (hn : ∀ r ∈ centers Z, r ≠ 0 → ‖c r‖ ≤ δ*s) (α : ℝ) :
    ‖transform w f α - s * geom 0 w α‖ ≤ X/Z^4 + δ*s*w + s*(X/Z^4) := by
  have hx := M.Xpos
  have hz := M.Zpos
  have he : ∀ (ha : ∀ j : ℤ, radius X Z ≤ |α-0-j|),
      ‖(s:ℂ) * geom 0 w α‖ ≤ s*(X/Z^4) := by
    intro ha
    rw [norm_mul,Complex.norm_of_nonneg hs]
    apply mul_le_mul_of_nonneg_left _ hs
    exact (geom_le M.radius_pos (by simpa using ha)).trans (radius_bound M)
  by_cases hf : Far X Z α
  · exact (norm_sub_le ..).trans (add_le_add ((h.away α hf).trans
      (le_add_of_nonneg_right (by positivity))) (he (by simpa using hf _ (center_zero M))))
  unfold Far at hf
  push Not at hf
  obtain ⟨r,hr,j,hj⟩ := hf
  have h₁ := h.close α r hr j hj
  by_cases h0 : r = 0
  · rw [h0,hc,Rat.cast_zero,sub_zero] at h₁
    exact h₁.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  have h₂ := separated M hr (center_zero M) (Ne.symm h0) hj
  apply (norm_sub_le ..).trans
  apply add_le_add _ (he (by simpa using h₂))
  apply (norm_le_norm_sub_add _ (c r * geom 0 w (α-r))).trans
  rw [norm_mul]
  exact add_le_add h₁ (mul_le_mul (hn _ hr h0) (geom_size _ _) (norm_nonneg _) (by positivity))

lemma Approx.grid (h : Approx X Z w f c) (M : Margins X Z) (hδ : 0 ≤ δ)
    (hs : 1/5 ≤ s) (hc : c 0 = (s:ℂ))
    (hn : ∀ r ∈ centers Z, r ≠ 0 → ‖c r‖ ≤ δ*s)
    (hw : w < m) (herr : X/Z^4 ≤ m/Z) (i : ℕ) :
    ‖hat m (slice m w f s) i - hat m (flat m w) i‖ ≤ δ + 6/Z := by
  have hs0 : 0 < s := by linarith
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hz := M.Zpos
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let α := (i:ℝ)/m
  have he : hat m (slice m w f s) i - hat m (flat m w) i =
      (transform w f α - s * geom 0 w α) / ((m:ℂ)*s) := by
    unfold hat
    rw [ft_slice hw,ft_flat hw]
    unfold α
    field_simp
  rw [he,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_of_nonneg hs0.le,
    div_le_iff₀ (by positivity)]
  apply (h.main_term M hδ hs0.le hc hn α).trans
  have hw' : (w:ℝ) ≤ m := Nat.cast_le.mpr hw.le
  calc
    _ ≤ m/Z + δ*s*m + s*(m/Z) := by gcongr
    _ ≤ 5*s*(m/Z) + δ*s*m + s*(m/Z) := by
      have he : 1 ≤ 5*s := by linarith
      exact add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) he) le_rfl) le_rfl
    _ = _ := by ring

theorem Approx.central (h : Approx X Z (8*v) f c) (M : Margins X Z) (hδ : 0 ≤ δ)
    (hs : 1/5 ≤ s) (hc : c 0 = (s:ℂ))
    (hn : ∀ r ∈ centers Z, r ≠ 0 → ‖c r‖ ≤ δ*s)
    (hv : 0 < v) (herr : X/Z^4 ≤ ((32*v:ℕ):ℝ)/Z)
    {B : Finset ℕ} (hB : B ⊆ Icc 1 v) (hb : 0 < B.card)
    (hcost : ((32*v:ℕ):ℝ)/B.card ≤ A) (ht : (δ+6/Z)*A ≤ 1/2)
    {x : ℕ} (hx : x ∈ Icc (2*v) (6*v)) :
    |((32*v:ℕ):ℝ)*smooth (32*v) B (slice (32*v) (8*v) f s) x - 1| ≤ 1/2 := by
  let m := 32*v
  have hm : 0 < m := by unfold m; omega
  have hsub : B ⊆ range m := fun _ hi =>
    mem_range.mpr (by have := (mem_Icc.mp (hB hi)).2; unfold m; omega)
  have he := smooth_error hm hsub hb
    (show x < m by have := (mem_Icc.mp hx).2; unfold m; omega)
    (fun i _ => h.grid M hδ hs hc hn (show 8*v < m by unfold m; omega) herr i)
  have hflat : smooth m B (flat m (8*v)) x = 1/(m:ℝ) :=
    smooth_const hB hb hx (fun i hi => by simp [flat,slice,hi])
  rw [hflat,mul_one_div,div_self (by positivity : (m:ℝ) ≠ 0)] at he
  have := M.Zpos
  exact he.trans ((mul_le_mul_of_nonneg_left hcost (by positivity)).trans ht)

end
end Goldbach.Triple
