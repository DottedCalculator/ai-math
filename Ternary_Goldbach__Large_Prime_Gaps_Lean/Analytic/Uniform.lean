import Analytic.Major

/-!
# Uniform cell estimate

At most one small rational centre is near a given frequency modulo one.
Every other term in the model has a small geometric sum. This includes
the wraparound arc at zero.
-/
namespace Goldbach.Fourier
open Finset OAI.Problem337.MinorArc
noncomputable section

def centers (Z : ℝ) := normalizedCenters (maxDen Z)

lemma den_le {Z : ℝ} {r : ℚ} (hr : r ∈ centers Z) :
    (r.den:ℝ) ≤ Z^16 :=
  (Nat.cast_le.mpr (mem_normalizedCenters.mp hr).2).trans (Nat.floor_le (by positivity))

lemma centers_count {X Z : ℝ} (M : Margins X Z) :
    ((centers Z).card:ℝ) ≤ Z^34 := by
  let V := maxDen Z
  let box := range V ×ˢ range (V+1)
  let f := fun r : ℚ => (r.num.toNat, r.den)
  have num (r : ℚ) (hr : r ∈ centers Z) : (r.num.toNat:ℚ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (mem_normalizedCenters.mp hr).1.1)
  have recov (r : ℚ) (hr : r ∈ centers Z) : ((f r).1:ℚ)/(f r).2 = r := by
    simp only [f,num r hr,Rat.num_div_den]
  have card : (centers Z).card ≤ box.card := by
    apply card_le_card_of_injOn f
    · intro r hr
      obtain ⟨hr',hd⟩ := mem_normalizedCenters.mp hr
      have hpos : (0:ℚ) < r.den := by exact_mod_cast r.den_pos
      have hh : (r.num.toNat:ℚ) < r.den :=
        (div_lt_one hpos).mp ((recov r hr).trans_lt hr'.2)
      exact mem_product.mpr ⟨mem_range.mpr (lt_of_lt_of_le (by exact_mod_cast hh) hd),
        mem_range.mpr (Nat.lt_succ_of_le hd)⟩
    intro r hr s hs he
    simpa only [recov r hr,recov s hs] using congrArg (fun p : ℕ × ℕ => (p.1:ℚ)/p.2) he
  apply (Nat.cast_le.mpr card).trans
  rw [show box = range V ×ˢ range (V+1) from rfl,card_product,card_range,card_range]
  push_cast
  have hV : (V:ℝ) ≤ Z^16 := Nat.floor_le (by positivity)
  have hV' : (V:ℝ)+1 ≤ Z^17 := by
    have := M.Z1
    have h16 := one_le_pow₀ (n:=16) this
    rw [pow_succ]
    nlinarith [M.z]
  apply (mul_le_mul (hV.trans (M.pow_le (show 16 ≤ 17 by decide))) hV'
    (by positivity) (by have := M.Zpos; positivity)).trans_eq
  rw [←pow_add]

variable {X Z α : ℝ} {l h : ℕ} {P : Line} {c : Cell}

lemma shift_int (α : ℝ) (j : ℤ) (t : ℕ) : wave (α-j) t = wave α t := by
  rw [wave,wave,sub_mul,e_sub,e_int_mul,map_one,mul_one]

lemma separated (M : Margins X Z) {r s : ℚ} {j : ℤ}
    (hr : r ∈ centers Z) (hs : s ∈ centers Z) (hne : s ≠ r)
    (hn : |α-r-j| < radius X Z) (i : ℤ) : radius X Z ≤ |α-s-i| := by
  by_contra! h
  have hgap := periodic_rational_separation (mem_normalizedCenters.mp hr).1
    (mem_normalizedCenters.mp hs).1 hne.symm (i-j)
  have hd : 1/(Z^16 * Z^16) ≤ |(r:ℝ)-s-↑(i-j:ℤ)| := by
    exact (one_div_le_one_div_of_le (by have := r.den_pos; have := s.den_pos; positivity)
      (mul_le_mul (den_le hr) (den_le hs) (Nat.cast_nonneg _) (by positivity))).trans hgap
  have hh := M.separated.trans_le hd
  rw [show (r:ℝ)-s-↑(i-j:ℤ) = (α-s-i)-(α-r-j) by push_cast; ring] at hh
  linarith only [hn,h,hh,abs_sub (α-s-i) (α-r-j)]

lemma coeff_small (M : Margins X Z) (hc : ((P.Q*c.m:ℕ):ℝ) ≤ Z) {r : ℚ} (hr : r ∈ centers Z) :
    ‖cellCoeff P c r‖ ≤ Z^17 := by
  apply (coeff_bound ..).trans
  exact (mul_le_mul hc (den_le hr) (Nat.cast_nonneg _) M.Zpos.le).trans_eq (by ring)

lemma tail_bound (M : Margins X Z) (hc : ((P.Q*c.m:ℕ):ℝ) ≤ Z) (l h : ℕ)
    (T : Finset ℚ) (hT : T ⊆ centers Z)
    (hfar : ∀ r ∈ T, ∀ i : ℤ, radius X Z ≤ |α-r-i|) :
    ‖∑ r ∈ T, cellCoeff P c r * geom l h (α-r)‖ ≤ X/Z^6 := by
  have hz := M.Zpos
  have hx := M.Xpos
  calc
    _ ≤ ∑ _r ∈ T, Z^17 * (1 / radius X Z) := by
      apply norm_sum_le_of_le
      intro r hr
      rw [norm_mul]
      exact mul_le_mul (coeff_small M hc (hT hr)) (geom_le M.radius_pos (hfar r hr))
        (norm_nonneg _) (by positivity)
    _ ≤ Z^34 * (Z^17 * (1 / radius X Z)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hT)).trans
        (centers_count M)) (by unfold radius; positivity)
    _ = X/Z^17 := by unfold radius; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hx.le (by positivity) (M.pow_le (by decide))

lemma near_bound (M : Margins X Z) (hap : APAt X) (hb : Band X P l h)
    (hc : ((P.Q*c.m:ℕ):ℝ) ≤ Z) {r : ℚ} (hr : r ∈ centers Z) {j : ℤ}
    (hn : |α-r-j| < radius X Z) :
    ‖cellSeries P c l h α - cellCoeff P c r * geom l h (α-r)‖ ≤ X/Z^6 := by
  have hz := M.Zpos
  have hx := M.Xpos
  have hp := P.pos
  have hi : ((P.Q*(c.m*r.den):ℕ):ℝ) ≤ Z^32 := by
    rw [← mul_assoc,Nat.cast_mul]
    exact (mul_le_mul hc (den_le hr) (by positivity) hz.le).trans
      ((show Z * Z^16 = Z^17 by ring).trans_le (M.pow_le (by decide)))
  have hj : ((c.m*r.den:ℕ):ℝ) ≤ Z^32 :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hp)).trans hi
  have hmain := rational_error (α:=α-j) M hap hb c r hi
  have heq : cellSeries P c l h (α-j) = cellSeries P c l h α := by
    simp only [cellSeries,series,shift_int]
  have hgeo : geom l h (α-j-r) = geom l h (α-r) := by
    rw [sub_right_comm]; simp only [geom,shift_int]
  rw [heq,hgeo,sub_right_comm α (j:ℝ)] at hmain
  have hb' : 1 + 8 * (h:ℝ) * |α-r-j| ≤ Z^69 := by
    have hu := mul_le_mul hb.upper hn.le (abs_nonneg _) hx.le
    rw [radius,mul_div_cancel₀ _ hx.ne'] at hu
    have h1 := one_le_pow₀ (n:=68) M.Z1
    rw [pow_succ]
    nlinarith only [hu,h1,M.z]
  apply hmain.trans
  calc
    _ ≤ Z^32 * (2 * (X/Z^128)) * Z^69 := by gcongr; exact M.saving
    _ = X/Z^6 * (2/Z^21) := by field_simp
    _ ≤ _ := by
      have h2 : 2 ≤ Z^21 := by
        have hh := M.pow_le (show 1 ≤ 21 by decide)
        rw [pow_one] at hh; linarith [M.z]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h2)

/-- Uniform Fourier approximation including every frequency, for a single
cell with Qm ≤ Z. There is no major/minor assumption in this conclusion. -/
theorem uniform_cell (M : Margins X Z) (hap : APAt X) (hb : Band X P l h)
    (hc : ((P.Q*c.m:ℕ):ℝ) ≤ Z) (α : ℝ) :
    ‖cellSeries P c l h α - ∑ r ∈ centers Z, cellCoeff P c r * geom l h (α-r)‖ ≤
      11 * (X/Z^6) := by
  by_cases hf : Far X Z α
  · apply (norm_sub_le ..).trans
    have ht := tail_bound M hc l h (centers Z) (Subset.refl _) (α:=α) hf
    linarith only [ht,minor_cell M hb c hc hf]
  unfold Far at hf
  push Not at hf
  obtain ⟨r,hr,j,hj⟩ := hf
  have ht := tail_bound M hc l h ((centers Z).erase r) (erase_subset ..)
    (α:=α) (fun s hs => separated M hr (mem_erase.mp hs).2 (mem_erase.mp hs).1 hj)
  have hmain := near_bound M hap hb hc hr hj
  rw [← add_sum_erase _ _ (show r ∈ centers Z from hr),←sub_sub]
  apply (norm_sub_le ..).trans
  linarith only [hmain,ht,norm_nonneg (cellSeries P c l h α - cellCoeff P c r * geom l h (α-r))]

end
end Goldbach.Fourier
