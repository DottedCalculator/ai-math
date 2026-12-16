import Analytic.MinorCell

/-!
# Rational Fourier coefficients of a sieve cell

Subdivide the cell modulo m·den(r). On each subcell the rational phase
is constant. Nonunit lifts contribute zero, and all other lifts use the
same prime distribution estimate, including in short partial sums.
-/
namespace Goldbach.Fourier
open Finset OAI.Problem337.MinorArc
noncomputable section

def liftCell (c : Cell) (r : ℚ) (v : ℕ) : Cell :=
  ⟨c.m * r.den, v, Nat.mul_pos c.pos r.den_pos⟩

def cellCoeff (P : Line) (c : Cell) (r : ℚ) : ℂ :=
  ∑ v ∈ range (c.m*r.den), (c.indicator v : ℂ) *
    wave r v * ((liftCell c r v).primeDensity P : ℂ)

lemma indicator_bound (c : Cell) (n : ℕ) : ‖(c.indicator n:ℂ)‖ ≤ 1 := by
  simp only [Cell.indicator]; split <;> simp

lemma primeDensity_bound (P : Line) (c : Cell) :
    ‖(c.primeDensity P:ℂ)‖ ≤ P.Q := by
  rw [Cell.primeDensity]
  split
  · have h : 1 ≤ ((P.Q*c.m).totient:ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos P.pos c.pos)
    rw [Complex.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) h
  simp

lemma coeff_bound (P : Line) (c : Cell) (r : ℚ) :
    ‖cellCoeff P c r‖ ≤ ((P.Q*c.m:ℕ):ℝ)*r.den := by
  calc
    _ ≤ ∑ _v ∈ range (c.m*r.den), (P.Q:ℝ) := by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_mul,norm_mul,wave,norm_e,mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (indicator_bound _ _)).trans
        (primeDensity_bound _ _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; push_cast; ring

lemma collapse (c : Cell) (r : ℚ) (t : ℕ) :
    ∑ v ∈ range (c.m*r.den), (c.indicator v:ℂ) * wave r v *
      ((liftCell c r v).indicator t:ℂ) = c.indicator t * wave r t := by
  have hm : 0 < c.m*r.den := Nat.mul_pos c.pos r.den_pos
  let w := t % (c.m*r.den)
  have hw : w < c.m*r.den := Nat.mod_lt _ hm
  have he : w ≡ t [MOD c.m*r.den] := Nat.mod_modEq _ _
  rw [sum_eq_single_of_mem w (mem_range.mpr hw)]
  · have hc : c.hits w ↔ c.hits t :=
      ⟨fun h => (he.of_dvd (dvd_mul_right _ _)).symm.trans h,
       fun h => (he.of_dvd (dvd_mul_right _ _)).trans h⟩
    have he' : c.indicator w = c.indicator t := by simp only [Cell.indicator,hc]
    have he'' : (liftCell c r w).indicator t = 1 := ite_eq_left he.symm
    rw [he',he'',Complex.ofReal_one,mul_one,wave,wave,e_modEq (dvd_mul_left _ _) he]
  intro v hv hn
  have hno : ¬ (liftCell c r v).hits t := fun h =>
    hn ((he.trans h).eq_of_lt_of_lt hw (mem_range.mp hv)).symm
  rw [show (liftCell c r v).indicator t = 0 from ite_eq_right hno,Complex.ofReal_zero,mul_zero]

lemma cellSeries_eq (P : Line) (c : Cell) (r : ℚ) (l h : ℕ) :
    cellSeries P c l h r =
      ∑ v ∈ range (c.m*r.den), (c.indicator v:ℂ) * wave r v *
        (↑(∑ t ∈ Ioc l h, (liftCell c r v).indicator t * theta (P.val t)):ℂ) := by
  simp only [Complex.ofReal_sum,mul_sum]
  conv_rhs => rw [sum_comm]
  unfold cellSeries series
  apply sum_congr rfl
  intro t _
  simp only [Complex.ofReal_mul]
  calc
    _ = ((c.indicator t:ℂ) * wave r t) * (theta (P.val t):ℂ) := by ring
    _ = _ := by
      rw [←collapse, sum_mul]
      apply sum_congr rfl
      intro v _
      ring

variable {X Z : ℝ} {P : Line} {l h : ℕ}

lemma Band.modulus_le (hb : Band X P l h) (M : Margins X Z) {m : ℕ}
    (hm : (m:ℝ) ≤ Z^32) : m ≤ P.val l := by
  have h : 5 ≤ Z := by linarith [M.z]
  apply (Nat.cast_le (α:=ℝ)).mp
  apply hm.trans
  apply le_trans _ hb.low
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ ≤ Z^32 * Z := by have := M.Zpos; gcongr
    _ = Z^33 := by ring
    _ ≤ _ := M.pow_le_X (by decide)

theorem rational_sum (M : Margins X Z) (hap : APAt X) (hb : Band X P l h)
    (c : Cell) (r : ℚ) (hsize : (↑(P.Q*(c.m*r.den)):ℝ) ≤ Z^32) :
    ‖cellSeries P c l h r - ((h:ℂ)-l)*cellCoeff P c r‖ ≤
      ((c.m*r.den:ℕ):ℝ) * (2 * X^(127/128:ℝ)) := by
  have hq := hb.modulus_le M hsize
  rw [cellSeries_eq,cellCoeff, mul_sum, ←sum_sub_distrib]
  calc
    _ ≤ ∑ _v ∈ range (c.m*r.den), 2*X^(127/128:ℝ) := by
      apply norm_sum_le_of_le
      intro v _
      have h' := Line.prime_prefix (P:=P) (c:=liftCell c r v)
        hap (hsize.trans M.ap) hq hb.high hb.ord
      rw [mul_left_comm ((h:ℂ)-l),←mul_sub,norm_mul,norm_mul,wave,norm_e,mul_one]
      apply (mul_le_of_le_one_left (norm_nonneg _) (indicator_bound c v)).trans
      rw [← Complex.ofReal_natCast h, ←Complex.ofReal_natCast l, ← Complex.ofReal_sub,
        ←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact h'
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

lemma rational_error {α : ℝ} (M : Margins X Z) (hap : APAt X) (hb : Band X P l h)
    (c : Cell) (r : ℚ) (hsize : (↑(P.Q*(c.m*r.den)):ℝ) ≤ Z^32) :
    ‖cellSeries P c l h α - cellCoeff P c r * geom l h (α-r)‖ ≤
      ((c.m*r.den:ℕ):ℝ) * (2 * X^(127/128:ℝ)) * (1 + 8*h*|α-r|) := by
  let f := fun n => (↑(c.indicator n * theta (P.val n)):ℂ) * wave r n - cellCoeff P c r
  have hx := M.Xpos
  have he : cellSeries P c l h α - cellCoeff P c r * geom l h (α-r) =
      series l h f (α-r) := by
    unfold cellSeries series geom
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hw : wave α i = wave r i * wave (α-r) i := by
      rw [wave,wave,wave,←e_add]
      congr 1; ring
    unfold f
    rw [hw,sub_mul,mul_assoc]
  rw [he]
  apply partial_bound _ _ hb.ord (by positivity)
  intro t ht hth
  have ht' := rational_sum M hap (show Band X P l t from
    ⟨ht,hb.low,(Nat.cast_le.mpr (P.mono.monotone hth)).trans hb.high⟩) c r hsize
  unfold f
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul, Nat.card_Ioc,Nat.cast_sub ht]
  exact ht'

end
end Goldbach.Fourier
