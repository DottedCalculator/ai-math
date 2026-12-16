import Analytic.Weights.Row

/-! # Prime first moment and leakage on the actual progression -/
namespace Goldbach.Weights.Row
open Finset Real
noncomputable section

variable {D : Design} {X Z V : ℝ} {Q : ℕ} {σ : Side} {a d A : ℕ}
  {S T : Finset ℕ} (W : Row D X Z V Q σ a d A S T)

def ratio (D : Design) (Q : ℕ) :=
  totRatio Q * (gain D.P D.a ^ 2 / mass D.P D.a)

lemma prime_term {i : ℕ} (hi : i ∈ W.I) :
    W.volume * ratio D Q / 5 - W.volume ≤
      ∑ t ∈ Ioc W.l W.h, W.wt t * theta ((W.coordinate i).val t) := by
  have hu := W.unit hi
  have hb : Z ≤ ((W.coordinate i).val W.l:ℝ) := W.setup.roomZ.trans
    ((show X/1000 ≤ X/10 by linarith [W.setup.X_pos]).trans
      (bottom_site σ a W.setup.qpos W.AQ W.setup.X_pos W.setup.roomQ i))
  have he := top_site σ a W.setup.qpos W.AQ W.setup.X_pos W.setup.roomQ (W.size i (.inl hi))
  have hq : (W.coordinate i).Q = Q := rfl
  have hq' : ((W.coordinate i).Q:ℝ)*D.modLimit ≤ Z := W.setup.moduli
  have hsz : Z ≤ X^(1/256:ℝ) := by
    have hh := W.setup.margin.pow_le (show 1 ≤ 32 by decide)
    rw [pow_one] at hh
    exact hh.trans W.setup.margin.ap
  have herr := (D.weight_expansion W.card.le W.small W.r).prime_transfer D.env.primes.pos
    W.ap hu W.setup.X_pos (hq'.trans hb) (hq'.trans hsz) he W.long.ord
  have hlow := (abs_le.mp (herr.trans (W.setup.prime_error W.long))).1
  have hmain := D.prime_mean W.disj W.card.le W.small hi (W.prime_works hi)
    (fun _ hn => W.roots.miss_under_prime D.env.primes hu (atIndex_eq W.start_ok i) hn)
  have hpos := W.setup.len_pos W.long
  have hnorm := le_mul_of_one_le_right hpos.le (D.normal_ge W.I W.J)
  have hwt := mul_le_mul_of_nonneg_left hmain
    (mul_nonneg hpos.le (zero_le_one.trans (totRatio_ge W.setup.qpos)))
  change -(len W.l W.h) ≤ (∑ t ∈ Ioc W.l W.h, W.wt t * theta ((W.coordinate i).val t)) -
    len W.l W.h * (totRatio Q * realMean (.prime (W.coordinate i) hu) (period D.P) W.wt) at hlow
  unfold ratio volume wt
  unfold wt at hlow
  linarith only [hwt,hnorm,hlow]

lemma theta_count {t : ℕ} (ht : t ∈ Ioc W.l W.h) :
    (∑ i ∈ W.I, theta ((W.coordinate i).val t)) ≤
      D.x * ((primesAt σ (W.L.val t) T).card:ℝ) := by
  rw [I,required,sum_image (index_inj σ W.frame W.sub),primesAt,← sum_boole,mul_sum]
  apply sum_le_sum
  intro i hi
  let j := index σ A i
  have hj : j ∈ W.I := mem_image_of_mem _ hi
  have hs := W.site_size ht (Or.inl hj)
  have he : (W.coordinate j).val t = σ.atPos (W.L.val t) i :=
    index_eq σ W.start_ok (W.frame.bound _ (W.sub hi)) t
  rw [← atIndex_site W.start_ok] at hs
  change _ ≤ D.x * (if Nat.Prime (σ.atPos (W.L.val t) i) then (1:ℝ) else 0)
  rw [←he,theta]
  split
  · next hp =>
    rw [mul_one,W.setup.logX]
    exact Real.log_le_log (by exact_mod_cast hp.pos) hs.2
  rw [mul_zero]

lemma mean :
    3 * (∑ t ∈ Ioc W.l W.h, W.wt t) ≤
      ∑ t ∈ Ioc W.l W.h, W.wt t * (↑(primesAt σ (W.L.val t) T).card:ℝ) := by
  have hlo := sum_le_sum (s:=W.I) (fun i hi => W.prime_term hi)
  rw [sum_const,nsmul_eq_mul,W.card,sum_comm] at hlo
  have hu : (∑ t ∈ Ioc W.l W.h, ∑ i ∈ W.I,
      W.wt t * theta ((W.coordinate i).val t)) ≤
      D.x * (∑ t ∈ Ioc W.l W.h, W.wt t * (↑(primesAt σ (W.L.val t) T).card:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    rw [←mul_sum,mul_left_comm D.x]
    exact mul_le_mul_of_nonneg_left (W.theta_count ht) (W.wt_nonneg _)
  have hgain : 1000 * D.x ≤ D.k * ratio D Q := W.setup.push
  have hpos := W.volume_pos
  have hs := W.setup.x_pos
  apply le_of_mul_le_mul_left _ hs
  linarith only [hlo,hu,mul_le_mul_of_nonneg_right hgain hpos.le,
    mul_le_mul_of_nonneg_right W.setup.kle hpos.le,
    mul_le_mul_of_nonneg_left W.bounds.2 hs.le,mul_pos hpos hs]

lemma leakage :
    (∑ t ∈ Ioc W.l W.h, W.wt t * ind (¬Clean σ (W.L.val t) A T)) * T.card ≤
      ∑ t ∈ Ioc W.l W.h, W.wt t := by
  have hx := W.setup.x_pos
  have hpos := W.volume_pos
  have hw := sum_le_sum (fun t ht => W.point_leak (t:=t) ht)
  rw [sum_comm] at hw
  have hmiss := sum_le_sum (s:=W.J) (fun i _ => W.setup.missed_weight W.long W.disj
    W.card.le W.small W.works i)
  rw [sum_const,nsmul_eq_mul] at hmiss
  have hJ := (Nat.cast_le.mpr W.small).trans D.few
  apply le_trans _ W.bounds.1
  rw [W.count]
  calc
    _ ≤ D.x * (5 * (1/D.x^20) * W.volume) * D.x := by
      apply mul_le_mul _ W.setup.kle (Nat.cast_nonneg _) (by positivity)
      exact (hw.trans hmiss).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
    _ = 5/D.x^18 * W.volume := by field_simp
    _ ≤ _ := by
      have hh := pow_le_pow_right₀ D.env.pos (show 1 ≤ 18 by decide)
      rw [pow_one] at hh
      have h₁ : 5/D.x^18 ≤ 1/6 := (div_le_iff₀ (by positivity)).mpr (by linarith [W.setup.huge])
      linarith only [mul_le_mul_of_nonneg_right h₁ hpos.le]

end
end Goldbach.Weights.Row
