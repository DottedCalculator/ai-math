import Analytic.Triple.Moments
import Goldbach.Triple.Mark

/-! # Each k-set contains a marked pair at every central index -/
namespace Goldbach.Triple
open Finset Real Weights _root_.Goldbach.Fourier
noncomputable section

def threshold (k : ℕ) := 1/(k:ℝ)^3

variable {D : Design} {X Z V δ U R : ℝ} {v d A x i : ℕ} {B S T : Finset ℕ}
  {σ : Side} {L : Line}

namespace Choice
variable (W : Choice D X Z V d A v S T σ L)

def marked (R : ℝ) (e : Edge) : Signal :=
  fun t => W.wt t * ind (marks σ R e (L.val t))

lemma marked_nn (R : ℝ) (e : Edge) (t : ℕ) : 0 ≤ W.marked R e t :=
  mul_nonneg (W.wt_nonneg _) (ind_nonneg _)

lemma sum_prime {t : ℕ} (ht : t ∈ Ioc 0 (8*v)) :
    (∑ i ∈ W.I, W.primeSignal i t) ≤
      (W.wt t * ((primesAt σ (L.val t) T).card:ℝ)) * D.x := by
  unfold primeSignal
  rw [←mul_sum,mul_assoc,mul_comm _ D.x]
  apply mul_le_mul_of_nonneg_left _ (W.wt_nonneg _)
  rw [I,required,sum_image (index_inj σ W.frame W.sub),primesAt,←sum_boole,mul_sum]
  apply sum_le_sum
  intro i hi
  let j := index σ A i
  have hj : j ∈ W.I := mem_image_of_mem _ hi
  have hs := W.site_size (mem_Ioc.mp ht).2 (Or.inl hj)
  have he : (W.coordinate j).val t = σ.atPos (L.val t) i :=
    index_eq σ W.start_ok (W.frame.bound _ (W.sub hi)) t
  rw [← atIndex_site W.start_ok] at hs
  change _ ≤ D.x * (if Nat.Prime (σ.atPos (L.val t) i) then (1:ℝ) else 0)
  rw [←he,theta]
  split
  · next hp =>
    rw [mul_one,W.setup.logX]
    exact Real.log_le_log (by exact_mod_cast hp.pos) hs.2
  rw [mul_zero]

lemma sum_upper (hd : Strings.Apart S R) (hr : R < A) {t : ℕ} (ht : t ∈ Ioc 0 (8*v)) :
    (∑ i ∈ W.I, W.primeSignal i t) ≤
      (W.wt t + W.leak t * T.card + (∑ e ∈ edges T, W.marked R e t)*T.card) * D.x := by
  have hl : A ≤ L.val t :=
    (Nat.le_mul_of_pos_left A (by decide : 0 < 2)).trans (W.start_ok.trans (Nat.le_add_right ..))
  have he := Triple.pointwise_mark (σ:=σ) W.frame W.sub hd hr hl
  apply (W.sum_prime ht).trans
  apply mul_le_mul_of_nonneg_right _ W.setup.x_pos.le
  apply (mul_le_mul_of_nonneg_left he (W.wt_nonneg _)).trans_eq
  unfold marked leak
  rw [←mul_sum]; ring

lemma many_at (h : Room D X Z V v δ U) (hd : Strings.Apart S R) (hr : R < A)
    (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    (hx : x ∈ Icc (2*v) (6*v)) :
    W.volume ≤ (∑ e ∈ edges T, smooth (32*v) B (W.marked R e) x) * T.card := by
  have hhi := smooth_mono (f:=fun t => ∑ i ∈ W.I, W.primeSignal i t)
    (g:=fun t => (W.wt t + W.leak t * T.card +
      (∑ e ∈ edges T, W.marked R e t)*T.card)*D.x) hB hx
    (fun _ ht => W.sum_upper hd hr ht)
  rw [smooth_sum,smooth_mul,smooth_add,smooth_add,smooth_mul,smooth_mul,smooth_sum] at hhi
  have hlo := sum_le_sum (s:=W.I) fun _ hi => W.prime_central h hi hB hb hcost hx
  rw [sum_const,nsmul_eq_mul,W.card] at hlo
  have h₀ := W.ordinary_central h hB hb hcost hx
  have h₁ := W.leak_central h hB hb hcost hx
  have h₂ : 1000*D.x ≤ D.k * Row.ratio D L.Q := W.setup.push
  have hv := W.volume_pos
  have hp := W.setup.x_pos
  apply le_of_mul_le_mul_right _ hp
  linarith only [hlo,hhi,mul_le_mul_of_nonneg_right h₀ hp.le,
    mul_le_mul_of_nonneg_right h₁ hp.le,mul_le_mul_of_nonneg_right h₂ hv.le,
    mul_pos hv hp]

lemma mark (h : Room D X Z V v δ U) (hd : Strings.Apart S R) (hr : R < A)
    (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    (hx : x ∈ Icc (2*v) (6*v)) :
    ∃ e ∈ edges T, threshold D.k ≤ ((32*v:ℕ):ℝ)*smooth (32*v) B (W.signal R e) x := by
  have hv := W.dom.pos
  have hsum := W.many_at h hd hr hB hb hcost hx
  have hne : (edges T).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty,zero_mul] at hsum
    exact (W.volume_pos.not_ge hsum)
  let F := fun e => smooth (32*v) B (W.marked R e) x
  obtain ⟨e,he,hmax⟩ := exists_max_image (edges T) F hne
  have hn : 0 ≤ F e := smooth_nn (by positivity) _ (fun _ _ => W.marked_nn ..) _
  have hh := sum_le_card_nsmul (edges T) F _ hmax
  rw [nsmul_eq_mul] at hh
  have he' : ((edges T).card:ℝ) ≤ (T.card:ℝ)^2 := by exact_mod_cast edges_card_le T
  have h₁ := hsum.trans (mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_right he' hn)) (Nat.cast_nonneg _))
  have hk : 0 < (D.k:ℝ) := by
    have := W.setup.kpos
    exact_mod_cast (show 0 < D.k by omega)
  refine ⟨e,he,?_⟩
  change 1/(D.k:ℝ)^3 ≤ ((32*v:ℕ):ℝ)*smooth (32*v) B
    (slice (32*v) (8*v) (W.marked R e) W.volume) x
  rw [smooth_slice hv hB hx _ W.volume_pos,div_le_div_iff₀ (by positivity) W.volume_pos]
  rw [W.count] at h₁
  change 1*W.volume ≤ F e * (D.k:ℝ)^3
  linarith only [h₁]

end Choice
end
end Goldbach.Triple
