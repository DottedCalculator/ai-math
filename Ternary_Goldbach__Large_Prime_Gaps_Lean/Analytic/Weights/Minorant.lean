import Analytic.Weights.Setup
import Goldbach.Weights.Neighbourhood

/-! # Subtracting the weights for each missed neighbour (§7, without power tests) -/
namespace Goldbach.Weights
open Finset Real _root_.Goldbach.Fourier
noncomputable section

lemma complete_abs {w : Law} {M : ℕ} {s : ℚ} {f : ℕ → ℝ} (hp : 0 < M)
    (hf : Periodic f M) (hn : ∀ t, 0 ≤ f t) :
    ‖complete w M f s‖ ≤ realMean w M f := by
  have hper := w.mean_lift (Nat.mul_pos hp s.den_pos) (dvd_mul_right M s.den)
    (fun t => (f t:ℂ)) (fun a b h => by rw [hf a b h])
  have aux (N : ℕ) : 0 ≤ realMean w N f :=
    div_nonneg (sum_nonneg fun i _ => hn i) (by positivity)
  have he : realMean w (M*s.den) f = realMean w M f := by
    rw [mean_cast,mean_cast] at hper
    exact Complex.ofReal_injective hper
  rw [←he,complete, Law.mean,realMean,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul,wave,norm_e,one_mul,Complex.norm_of_nonneg (hn _)]

lemma realMean_sub (w : Law) (M : ℕ) (f g : ℕ → ℝ) :
    realMean w M (fun i => f i - g i) = realMean w M f - realMean w M g := by
  simp only [realMean,sum_sub_distrib,sub_div]

lemma realMean_sum (w : Law) (M : ℕ) (J : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    realMean w M (fun i => ∑ j ∈ J, f j i) = ∑ j ∈ J, realMean w M (f j) := by
  simp only [realMean,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

namespace Design
variable (D : Design) {I J : Finset ℕ} {r : Flag → ℕ} {w : Law}

def raw (I J : Finset ℕ) (r : Flag → ℕ) (t : ℕ) :=
  D.weight I J r t - ∑ i ∈ J, D.missed I J r i t

lemma raw_le (I J : Finset ℕ) (r : Flag → ℕ) (t : ℕ) :
    D.raw I J r t ≤ D.weight I J r t := sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)

lemma raw_pos (hd : Disjoint I J) {t : ℕ} (ht : 0 < D.raw I J r t) :
    ∀ i ∈ J, ¬ Miss D.B r i t := by
  intro i hi hm
  have h := single_le_sum (f:=fun i => D.missed I J r i t) (fun _ _ => sq_nonneg _) hi
  have hh := sub_pos.mp ht
  exact hh.not_ge ((D.at_miss hd hi hm).trans_le h)

lemma raw_expansion (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) (r : Flag → ℕ) :
    Expansion (period D.P) D.modLimit ((1+D.x)*D.sumLimit) (D.raw I J r) := by
  have h := (D.weight_expansion hi hj r).sub (Expansion.sum J
    (fun i => D.missed I J r i) (fun _ => D.sumLimit)
    (fun i _ => D.missed_expansion hi hj r i))
  apply h.weaken
  rw [sum_const,nsmul_eq_mul,add_mul,one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans D.few)
    Setup.cost_pos.le) _

lemma leak_total (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) :
    (∑ i ∈ J, realMean w (period D.P) (D.missed I J r i)) ≤ 4/D.x^19 * D.normal I J := by
  have hx := zero_lt_one.trans_le D.env.pos
  calc
    _ ≤ ∑ _ ∈ J, 4 * (1/D.x^20) * D.normal I J :=
      sum_le_sum fun i _ => (le_abs_self _).trans (D.miss_mean hd hi hj hw i)
    _ ≤ D.x * (4 * (1/D.x^20) * D.normal I J) := by
      rw [sum_const,nsmul_eq_mul]
      have := D.normal_pos I J
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans D.few) (by positivity)
    _ = _ := by field_simp

lemma raw_lower (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) (hx : 1000 ≤ D.x) :
    D.normal I J / 8 ≤ realMean w (period D.P) (D.raw I J r) := by
  unfold raw
  rw [realMean_sub,realMean_sum]
  have h := D.weight_mean hd hi hj hw
  have hd' : D.x ≤ D.x^19 := by
    simpa using pow_le_pow_right₀ D.env.pos (show 1 ≤ 19 by decide)
  have hc : 4/D.x^19 ≤ 1/20 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith only [h.1,D.leak_total hd hi hj hw,
    mul_le_mul_of_nonneg_right hc (D.normal_pos I J).le,D.normal_pos I J]

lemma raw_fourier (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) (s : ℚ) (hc : Supported w D.P s) :
    ‖complete w (period D.P) (D.raw I J r) s‖ ≤
      (2 * (s.den:ℝ)^(-(4/5:ℝ)) +
        min (4/D.x^19) (D.x*(2 * (s.den:ℝ)^(-(4/5:ℝ))))) * D.normal I J := by
  unfold raw
  rw [complete_sub,complete_sum,add_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · exact (D.weight_decay hd hi hj hw s hc).trans_eq (by ring)
  apply (norm_sum_le ..).trans
  have hm := D.normal_pos I J
  rw [min_mul_of_nonneg _ _ hm.le]
  apply le_min
  · apply le_trans _ (D.leak_total hd hi hj hw)
    apply sum_le_sum
    intro i _
    exact complete_abs D.env.primes.pos
      (fun _ _ => square_periodic (D.fits hi
        ((card_le_card (erase_subset i J)).trans hj)).cols _ _) (D.missed_nn I J r i)
  calc
    _ ≤ ∑ _ ∈ J, 2 * D.normal I J * (s.den:ℝ)^(-(4/5:ℝ)) :=
      sum_le_sum fun i _ => D.miss_decay hd hi hj hw i s hc
    _ ≤ D.x * (2 * D.normal I J * (s.den:ℝ)^(-(4/5:ℝ))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans D.few) (by positivity)
    _ = _ := by ring

end Design
end
end Goldbach.Weights
