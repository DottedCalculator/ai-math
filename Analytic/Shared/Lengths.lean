import Analytic.Shared.Existence

/-! # Many lengths with a probability distribution of first pairs
that is independent of the target -/
namespace Goldbach.Shared
open Real Filter Asymptotics Finset Weights _root_.Goldbach.Fourier
noncomputable section

def Pools : Prop :=
  ∃ (c K : ℝ) (M : ℝ → ℝ), 0 < c ∧ 0 < K ∧ NearLinear M ∧
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ c * H X →
      LengthFamily X c K d (fun g => Nonempty (Pool X c (M X) (loss X) g))

lemma big_value {D : Design} {X Z V : ℝ} {Q : ℕ} (h : Setup D X Z V Q) : 1 ≤ V := by
  have he : 1 ≤ exp (capLog D.k D.x) := by
    have hp := h.x_pos
    have hl : 0 < log D.x := by linarith [h.logx]
    exact one_le_exp (by unfold capLog; positivity)
  exact (one_le_mul_of_one_le_of_one_le
    (by linarith [h.huge] : 1 ≤ 8*D.x) he).trans h.room_cap

theorem pool_families (hap : SmallModulusPNT) : Pools := by
  obtain ⟨k,L,hk,hL,design⟩ := supplies
  have hk' : 0 < k := by omega
  obtain ⟨τ,ht,ht',cov⟩ := Analytic.cover_frames k hk shiftFraction_pos
  obtain ⟨c₀,hc₀,hR⟩ := third_screen (fun _ => Analytic.cutoff_bound) _ shiftFraction_pos
  obtain ⟨B,hB,hdvd,gen⟩ := frames (cliqueSize k) (cutoff k)
  let δ := τ / (4 * (B:ℝ)^2)
  have hδ : 0 < δ := by unfold δ; positivity
  let c := min (min 1 c₀) (min (δ/2) (δ/(2*B)))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hcc : c ≤ c₀ := (min_le_left ..).trans (min_le_right ..)
  have hcd : c < δ := lt_of_le_of_lt ((min_le_right ..).trans
    (min_le_left ..) : c ≤ δ/2) (by linarith)
  have hcb : c ≤ δ/(2*B) := (min_le_right ..).trans (min_le_right ..)
  let M := fun X => X / exp (2*L X + log (4*(k:ℝ)^3))
  refine ⟨c,Dilates.bound B,M,hc,Dilates.bound_pos hB,nearLinear_of_log_loss (cost_small hL k),?_⟩
  filter_upwards [hap,design,cov δ hδ,hR,wheel_light hδ,cap_scale hL hk',
    tendsto_H.eventually (eventually_gt_atTop 0),tendsto_H₀.eventually (eventually_gt_atTop 0),
    tendsto_log_atTop.eventually (eventually_tolerable zero_lt_one),
    eventually_ge_atTop (2:ℝ),H_sublinear.bound (show (0:ℝ)<1/100 by norm_num)]
    with X hAP hD hcov hf hlight hcap hh hh₀ htol hx hsm d hd hd'
  have hx0 : 0 < X := by linarith
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos hh,abs_of_pos hx0] at hsm
  apply select_frames ht' hB hdvd gen (show δ = _ from rfl) hc hcb hh.le hd hd'
  intro m A S F
  have hsmall : (A:ℝ) ≤ H X := F.upper.trans (mul_le_of_le_one_left hh.le ht')
  have hbig : δ * H X ≤ (A:ℝ) :=
    F.lower.trans (Nat.cast_le.mpr (Nat.le_of_dvd F.Dpos (frame_dvd_D hk F)))
  obtain ⟨D,he,he',ctrl,Hs⟩ := hD A F.Dpos hsmall
  have htol' : Tolerable D.x 1 := Hs.logX.symm ▸ htol
  have hfew : FewNeighbours (wheel (log X) A) D.h (c * H₀ X) := by
    rw [he']
    intro a
    apply le_trans _ (hf _ a (dvd_mul_left _ A))
    apply card_le_card
    exact filter_subset_filter _ (range_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hcc hh₀.le))) 1))
  have hcover : Cover A (wheel (log X) A) D.h D.k := by
    rw [he,he']
    exact hcov m A S F
  have hcD : exp (L X)/X*(D.k:ℝ)^3/loss X ≤ scale X/X := by rwa [he]
  have hM : M X * (exp (L X)/X*(D.k:ℝ)^3*exp (L X)) ≤ 1/4 := by
    rw [he]; exact (cost_identity hk' X (L X) hx0).le
  obtain ⟨U,hU⟩ := make_sieve Hs ctrl htol' hAP (hlight A hbig hsmall)
    F.toFrame hsmall hcover (mul_pos hc hh₀).le (mul_le_of_le_one_left hh₀.le hc1)
    hfew (big_value Hs) (loss_pos hx0) (loss_le (by linarith)) hcD hM
  have hF : Admissible X τ δ D.k m A S := by rwa [he]
  exact hU.pool (by rwa [he]) hF hx (by linarith) ((mul_lt_mul_of_pos_right hcd hh).trans_le F.lower)

end
end Goldbach.Shared
