import Analytic.ArcScale
import OAI.NumberTheory.PrimeGaps.MangoldtBounds

/-!
# Power-saving minor arc estimate with room for residue-cell expansion

The frequency tested outside the rational arcs is Qα. Imposing one cell
modulo Qm shifts α by j/(Qm). A short rational approximation to that
shifted frequency would yield a rational approximation to Qα with
denominator at most m times as large.
-/
namespace Goldbach.Fourier
open Real Finset OAI.Problem337 OAI.Problem337.MinorArc
noncomputable section
variable {X Z α : ℝ}

def Far (X Z α : ℝ) : Prop :=
  ∀ r ∈ normalizedCenters (maxDen Z), ∀ l : ℤ, radius X Z ≤ |α-r-l|

lemma den_mul_sub (Q j : ℕ) {m : ℕ} (hm : 0 < m) (r : ℚ) :
    ((Q:ℚ)*r - j/m).den ≤ r.den * m := by
  have hr : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hx : (m:ℚ) ≠ 0 := by positivity
  let z : ℤ := (Q:ℤ)*r.num*m - j*r.den
  have he : (Q:ℚ)*r - j/m = Rat.divInt z (↑(r.den*m:ℕ)) := by
    rw [Rat.divInt_eq_div]
    dsimp [z]
    push_cast
    have h := Rat.num_div_den r
    have hnum := (div_eq_iff hr).mp h
    rw [hnum]
    field_simp
  rw [he]
  exact Nat.le_of_dvd (Nat.mul_pos r.den_pos hm)
    (Int.natCast_dvd_natCast.mp (Rat.den_dvd ..))

lemma far_approx (M : Margins X Z) {m Q : ℕ} (hm : 0 < m) (hq : 0 < Q)
    (hsize : ((Q*m:ℕ):ℝ) ≤ Z) (hf : Far X Z (Q*α)) (j : ℕ) :
    ∃ a : ℤ, ∃ q : ℕ, Z^14 ≤ (q:ℝ) ∧ q ≤ depth X Z ∧ 0 < q ∧
       IsCoprime a (q:ℤ) ∧
       |α + j/((Q:ℝ)*m) - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
  let β := α + j/((Q:ℝ)*m)
  obtain ⟨r,hd,happ⟩ := exists_dirichlet_approximation β M.depth_pos
  have he := arc_error_le_den_sq hd happ
  refine ⟨r.num,r.den,?_,hd,r.den_pos,r.isCoprime_num_den,by simpa [β,Rat.cast_def] using he⟩
  by_contra! hlo
  have hz := M.Zpos
  have hm' : (m:ℝ) ≤ Z :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left m hq)).trans hsize
  have hq' : (Q:ℝ) ≤ Z :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right Q hm)).trans hsize
  let s := (Q:ℚ)*r - j/m
  have hsc : (s.den:ℝ) ≤ Z^16 := by
    apply (Nat.cast_le.mpr (den_mul_sub Q j hm r)).trans
    rw [Nat.cast_mul]
    calc
      _ ≤ Z^14 * Z := by gcongr
      _ = Z^15 := by ring
      _ ≤ Z^16 := M.pow_le (by decide)
  have hs : Int.fract s ∈ normalizedCenters (maxDen Z) :=
    mem_normalizedCenters.mpr ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
      by rw [fract_den]; exact Nat.le_floor hsc⟩
  have hfar := hf _ hs ⌊s⌋
  rw [sub_sub, ← Rat.cast_intCast, ← Rat.cast_add, Int.fract_add_floor] at hfar
  have hdist : Q*α - (s:ℝ) = Q * (β - r) := by
    dsimp [s,β]; push_cast; field_simp; ring
  rw [hdist,abs_mul,abs_of_pos (by positivity : 0 < (Q:ℝ))] at hfar
  have hdepth := M.depth_pos
  have hd1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have happ' : |β-r| ≤ 1 / (depth X Z:ℝ) :=
    (show |β-r| ≤ 1 / ((r.den:ℝ) * depth X Z) from happ).trans
      (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hd1))
  have hmain : (Q:ℝ) * |β-r| < radius X Z := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left happ' (by positivity : 0 ≤ (Q:ℝ)))
    rw [← mul_div_assoc, mul_one,radius,div_lt_div_iff₀ (by positivity) M.Xpos]
    calc
      _ ≤ Z * (2 * (depth X Z:ℝ) * Z^64) :=
        mul_le_mul hq' M.depth_lower M.Xpos.le hz.le
      _ = 2 * Z^65 * depth X Z := by ring
      _ < Z^3 * Z^65 * depth X Z := by
        have h3 : 2 < Z^3 := by
          have h := M.pow_le (show 1 ≤ 3 by decide)
          rw [pow_one] at h; linarith [M.z]
        gcongr
      _ = _ := by ring
  exact hfar.not_gt hmain

lemma minor_envelope (M : Margins X Z) {n q : ℕ} (hn : (n:ℝ) ≤ X)
    (hl : Z^14 ≤ (q:ℝ)) (hu : q ≤ depth X Z) :
    Vaughan.approximationEnvelope n q ≤ 3 * (X / Z^7) := by
  have hz := M.Zpos
  have hx := M.Xpos
  have he : Z^7 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by positivity) (by positivity),←pow_mul]
    exact hl
  have ht : (q:ℝ) ≤ X/Z^14 := by
    apply ((Nat.cast_le.mpr hu).trans M.depth_upper).trans
    exact div_le_div_of_nonneg_left hx.le (by positivity) (M.pow_le (by decide))
  have h₁ := div_le_div₀ hx.le hn (by positivity) he
  have h₂ := (Real.rpow_le_rpow (Nat.cast_nonneg _) hn (show (0:ℝ) ≤ 4/5 by norm_num)).trans M.power
  have h₃ : Real.sqrt ((n:ℝ)*q) ≤ X/Z^7 := by
    rw [Real.sqrt_le_left (by positivity)]
    apply (mul_le_mul hn ht (Nat.cast_nonneg _) hx.le).trans_eq
    rw [div_pow,←pow_mul]; ring
  unfold Vaughan.approximationEnvelope
  linarith only [h₁,h₂,h₃]

def primeSeries (l h : ℕ) (α : ℝ) := series l h (fun i => (theta i:ℂ)) α

theorem minor_prefix (M : Margins X Z) {n q : ℕ} {a : ℤ}
    (hnl : X/5 ≤ n) (hn : (n:ℝ) ≤ X) (hl : Z^14 ≤ (q:ℝ)) (hu : q ≤ depth X Z)
    (hq : 0 < q) (hcop : IsCoprime a (q:ℤ)) (happ : |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖primeSeries 0 n α‖ ≤ 5 * (X/Z^6) := by
  have hz := M.Zpos
  have hx := M.Xpos
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.cast_pos.mp hn0
  have hqn : q ≤ n := by
    have hb : 5 ≤ Z^64 := by
      have h := M.pow_le (show 1 ≤ 64 by decide)
      rw [pow_one] at h; linarith [M.z]
    exact Nat.cast_le.mp (((Nat.cast_le.mpr hu).trans M.depth_upper).trans
      ((div_le_div_of_nonneg_left hx.le (by norm_num) hb).trans hnl))
  let S := Vaughan.weightedSum (Ioc 0 n) (fun j => wave α j) ArithmeticFunction.vonMangoldt
  have hS : ‖S‖ ≤ 3 * (X/Z^6) := by
    apply (M.vaughan n hnl α a q hq hcop happ hqn).trans
    have hlog : 16200 * (log n)^4 ≤ Z := by
      apply le_trans _ M.logs
      have := log_natCast_nonneg n
      gcongr
    have he : 0 ≤ Vaughan.approximationEnvelope n q :=
      Vaughan.approximationEnvelope_nonneg n q (Nat.cast_nonneg _)
    apply (mul_le_mul hlog (minor_envelope M hn hl hu) he hz.le).trans_eq
    field_simp
  have hdiff : ‖S - primeSeries 0 n α‖ ≤ 2 * Real.sqrt n * Real.log n := by
    unfold S primeSeries series Vaughan.weightedSum
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Ioc 0 n, (ArithmeticFunction.vonMangoldt i - OAI.LargePrimeGaps.theta i) := by
        apply norm_sum_le_of_le
        intro i _
        change ‖(ArithmeticFunction.vonMangoldt i:ℂ)*wave α i - (theta i:ℂ)*wave α i‖ ≤ _
        rw [←sub_mul, norm_mul, wave, norm_e,mul_one,←Complex.ofReal_sub]
        exact (Complex.norm_of_nonneg (sub_nonneg.mpr
          (OAI.LargePrimeGaps.theta_le_vonMangoldt i))).le
      _ = _ := OAI.LargePrimeGaps.sum_vonMangoldt_sub_theta n
      _ ≤ _ := Chebyshev.psi_sub_theta_le hn1
  have hroot : Real.sqrt n ≤ X/Z^7 := by
    rw [Real.sqrt_le_left (by positivity),div_pow,←pow_mul,le_div_iff₀ (by positivity)]
    exact (mul_le_mul hn (M.pow_le_X (by decide)) (by positivity) hx.le).trans_eq (sq X).symm
  have hlog := (Real.log_le_log hn0 hn).trans M.log_le
  have hsmall : 2 * Real.sqrt n * log n ≤ 2 * (X/Z^6) := by
    calc
      _ ≤ 2 * (X/Z^7) * Z := mul_le_mul (by gcongr) hlog (log_natCast_nonneg _) (by positivity)
      _ = _ := by field_simp
  linarith only [hS,hdiff,hsmall,norm_le_norm_sub_add (primeSeries 0 n α) S,
    norm_sub_rev S (primeSeries 0 n α)]

end
end Goldbach.Fourier
