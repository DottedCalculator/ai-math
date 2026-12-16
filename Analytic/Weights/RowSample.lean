import Analytic.Weights.RowCount
import Analytic.Weights.ThirdWeight

/-! # Transport of mass from progression indices to starts -/

namespace Goldbach.Weights
open Finset Real _root_.Goldbach.Fourier
noncomputable section

namespace Row
variable {D : Design} {X Z V : ℝ} {Q : ℕ} {σ : Side} {a d A : ℕ}
  {S T : Finset ℕ} (W : Row D X Z V Q σ a d A S T)

def raw : Mass where
  carrier := (Ioc W.l W.h).image W.L.val
  w n := W.wt ((n-W.L.A)/W.L.Q)
  nonneg := fun _ _ => W.wt_nonneg _

lemma raw_w (t : ℕ) : W.raw.w (W.L.val t) = W.wt t := by
  simp only [raw,Line.val,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ W.L.pos]

lemma raw_total : W.raw.total = ∑ t ∈ Ioc W.l W.h, W.wt t := by
  unfold Mass.total
  change (∑ t ∈ (Ioc W.l W.h).image W.L.val, W.raw.w t) = _
  rw [sum_image W.L.mono.injective.injOn]
  exact sum_congr rfl fun i _ => W.raw_w i

lemma raw_lower : W.volume/6 ≤ W.raw.total := by rw [raw_total]; exact W.bounds.1

lemma raw_pos : 0 < W.raw.total := (div_pos W.volume_pos (by norm_num)).trans_le W.raw_lower

lemma raw_avg (f : ℕ → ℝ) :
    W.raw.normalize.avg f =
      (∑ t ∈ Ioc W.l W.h, W.wt t * f (W.L.val t)) / W.raw.total := by
  change (∑ t ∈ (Ioc W.l W.h).image W.L.val, W.raw.w t / W.raw.total * f t) = _
  rw [sum_image W.L.mono.injective.injOn,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [raw_w]; ring

lemma raw_cap : W.raw.normalize.Cap (V/X) := by
  have hx := W.setup.X_pos
  have hq := W.setup.qpos
  have hx' := W.setup.x_pos
  have hcap := W.setup.room
  have hlen := W.long.length
  have hm : 1 ≤ D.normal W.I W.J := D.normal_ge ..
  have hv : 0 ≤ V := le_trans (by positivity) hcap
  have hl : X/(200*Q) ≤ W.volume :=
    hlen.trans (le_mul_of_one_le_right (W.setup.len_pos W.long).le hm)
  intro n hn
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (show n ∈ (Ioc W.l W.h).image W.L.val from hn)
  change W.raw.w (W.L.val t) / W.raw.total ≤ _
  rw [raw_w,div_le_div_iff₀ W.raw_pos hx]
  have h₁ : 1200 * Q * exp (capLog D.k D.x) ≤ V := by
    apply le_trans _ hcap
    rw [mul_assoc (10000:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    nlinarith [W.setup.hq,W.setup.huge]
  calc
    _ ≤ exp (capLog D.k D.x) * X := mul_le_mul_of_nonneg_right (W.bounded ht) hx.le
    _ = (1200*Q*exp (capLog D.k D.x)) * (X/(200*Q)/6) := by field_simp; ring
    _ ≤ _ := mul_le_mul h₁ ((div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 6)).trans
      W.raw_lower) (by positivity) hv

lemma raw_spectrum (s : ℚ) :
    W.raw.normalize.amp (wave ((s:ℝ)/Q)) =
      wave ((s:ℝ)/Q) W.L.A * twistedSum W.wt W.l W.h s / (W.raw.total:ℂ) := by
  change (∑ t ∈ (Ioc W.l W.h).image W.L.val,
    (↑(W.raw.w t / W.raw.total):ℂ) * wave ((s:ℝ)/Q) t) = _
  rw [sum_image W.L.mono.injective.injOn,twistedSum,mul_sum]
  conv_rhs => rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro t _
  have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast W.setup.qpos.ne'
  have he : wave ((s:ℝ)/Q) (W.L.val t) = wave ((s:ℝ)/Q) W.L.A * wave s t := by
    rw [Line.val,wave_add]
    congr 1
    rw [wave,wave,Nat.cast_mul,show W.L.Q=Q from rfl,←mul_assoc,div_mul_cancel₀ _ hq]
  rw [raw_w,he,Complex.ofReal_div]
  ring

lemma raw_regular : regular W.raw.normalize Q Z 18 := by
  intro s hs
  rw [raw_spectrum,norm_div,norm_mul,wave,norm_e,one_mul,Complex.norm_of_nonneg W.raw_pos.le,
    div_le_iff₀ W.raw_pos]
  apply (W.setup.weight_wave W.long W.disj W.card.le W.small W.works s hs).trans
  have hh : 0 ≤ (s.den:ℝ)^(-(4/5:ℝ)) := by positivity
  have h := W.raw_lower
  unfold volume at h
  linarith only [mul_le_mul_of_nonneg_right h hh]

theorem sample : Sample σ X (V/X) A Q a T W.raw.normalize := by
  refine ⟨?_,?_,W.raw_cap,⟨Mass.normalize_total W.raw_pos,?_,?_⟩⟩
  · intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show n ∈ (Ioc W.l W.h).image W.L.val from hn)
    exact W.band ht
  · intro n hn
    obtain ⟨t,_,rfl⟩ := mem_image.mp (show n ∈ (Ioc W.l W.h).image W.L.val from hn)
    exact start_residue a W.setup.qpos t
  · rw [raw_avg,le_div_iff₀ W.raw_pos,raw_total]
    exact W.mean
  rw [raw_avg,div_mul_eq_mul_div,div_le_iff₀ W.raw_pos,one_mul,raw_total]
  exact W.leakage

end Row

theorem Setup.rows {D : Design} {X Z V : ℝ} {Q d A : ℕ} {S : Finset ℕ}
    (H : Setup D X Z V Q) (hap : APAt X) (F : Frame S d A) (hd : A ∣ Q)
    (ha : (A:ℝ) ≤ Goldbach.H X) : RowWeights X Z V 18 D.k A Q D.h S := by
  intro σ a T hT ht hs hall
  obtain ⟨r,hr⟩ := roots_exist (L:=start a Q H.qpos) D.env.primes H.noQ (2*A)
  let W : Row D X Z V Q σ a d A S T :=
    ⟨H,hap,RowFrame.of_frame F hd,Nat.le_of_dvd H.qpos hd,hd,ha,hT,ht,hs,hall,r,hr⟩
  exact ⟨W.raw.normalize,W.sample,W.raw_regular⟩

end
end Goldbach.Weights
