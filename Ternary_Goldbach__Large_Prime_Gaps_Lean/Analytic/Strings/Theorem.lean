import Analytic.Strings.Positions
import Analytic.Strings.Select

/-! # The reflected-string theorem with an arbitrary prescribed divisor -/
namespace Goldbach.Strings
open Real Filter Finset Weights _root_.Goldbach.Fourier
noncomputable section

theorem strings (hap : SmallModulusPNT) : StringTheorem := by
  intro n hn
  obtain ⟨k,L,hk,hL,designs⟩ := tuned_designs (n+1)
  have hk' : 0 < k := by omega
  let K := size (n+1) k
  have hK : n+1 ≤ K := le_trans (by omega : n+1 ≤ k) (le_max_left ..)
  have hK0 : 0 < K := by omega
  let B := (cutoff K).factorial
  have hB : 0 < B := Nat.factorial_pos _
  have heven : 2 ∣ B := Nat.dvd_factorial (by decide) (by unfold cutoff; omega)
  obtain ⟨τ,hτ,hτ',hcov⟩ := Analytic.preliminary K shiftFraction_pos
  obtain ⟨c₀,hc₀,hR⟩ := third_screen (fun _ => Analytic.cutoff_bound) _ shiftFraction_pos
  let c := min (min 1 c₀) (min (τ/(32*K*B)) ((τ/(2*B))^n/multiplicity K))
  have hm := multiplicity_pos K
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hcc : c ≤ c₀ := (min_le_left ..).trans (min_le_right ..)
  have hcs : c ≤ τ/(32*K*B) := (min_le_right ..).trans (min_le_left ..)
  have hcv : c ≤ (τ/(2*B))^n / multiplicity K := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨R,hrow⟩ := rowConstant_exists
  have hrow0 := hrow.1
  have hsc := scaleK_pos hk'
  let η := 1/8 / ((scaleK k:ℝ)^3 * (18*R))
  have hη : 0 < η := by unfold η; positivity
  let M := fun X => X / exp (2*L X + log (4*(scaleK k:ℝ)^3))
  refine ⟨c,M,hc,nearLinear_of_log_loss (cost_small hL (scaleK k)),?_⟩
  filter_upwards [hap,designs,
    tendsto_log_atTop.eventually (hcov (τ/2) (by positivity)),hR,
    tendsto_log_atTop.eventually (eventually_tolerable hη),
    subpower_constant hL (show 0 < (scaleK k:ℝ)^3 by positivity),
    few_large_factors hK0,tendsto_H.eventually (eventually_gt_atTop 0),
    tendsto_H₀.eventually (eventually_gt_atTop 0)] with X hAP hdes hcv' hf htol hcap hpr hh hh₀ d hd hsmall N hn'
  obtain ⟨j,hj,hlo,hhi,hr,hcount⟩ := choose_scale hB hK0 hτ hd hh hcs hsmall
  let W := B*d
  let A := W*2^j
  let Q := wheel (log X) A
  let Y := points W (2^j)
  let b := bans W (screen (log X)) (2^j) K
  have hW : 0 < W := Nat.mul_pos hB hd
  have hA : 0 < A := Nat.mul_pos hW (by positivity)
  have hAH : (A:ℝ) ≤ H X := hhi.trans (mul_le_of_le_one_left hh.le hτ')
  have hsub : ((2^j:ℕ):ℝ) ≤ H X :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hW)).trans hAH
  have hban : FewBans Y b K := few hW hK0 hj (hpr _ hsub)
  have hsz : Y.card = 2^j := points_size hW _
  have hp : 0 < Y.card := by rw [hsz]; positivity
  have hcA : c * H X < A := by
    have ht : (1:ℝ) < 16 * K := by
      have : (1:ℝ) ≤ K := by exact_mod_cast hK0
      linarith
    exact (lt_mul_of_one_lt_right (mul_pos hc hh) ht).trans_le hr
  obtain ⟨D,hkD,hhD,tune,Hs⟩ := hdes A hA hAH
  have ht : Tolerable D.x η := Hs.logX.symm ▸ htol
  have hcost : η * ((scaleK D.k:ℝ)^3 * (18*R)) ≤ 1/8 := by
    rw [hkD,show η = _ from rfl,div_mul_cancel₀ _ (by positivity)]
  have hcap' : exp (L X) * (scaleK D.k:ℝ)^3 ≤ scale X := by rwa [hkD]
  have hM : M X * (cap D.k X (exp (L X)) * exp (L X)) ≤ 1/4 := by
    rw [cap,hkD]
    exact (cost_identity hsc X (L X) Hs.X_pos).le
  have hfew : FewNeighbours Q D.h (c * H₀ X) := by
    rw [hhD]
    intro a
    apply le_trans _ (hf _ a (dvd_mul_left _ A))
    apply card_le_card
    exact filter_subset_filter _ (range_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hcc hh₀.le))) 1))
  have cover : Cover A Q D.h (size (n+1) D.k) := by
    rw [hkD,hhD]
    apply hcv' A hlo hhi
    intro p hp h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos h) d) _
  let property := fun g : Vector n => GoodVector X c d g ∧ Solutions X c (M X) d N g
  have make : ∀ S ∈ layouts Y b K, ∃ U ⊆ S, ∃ hu : U.card = n+1, property (gaps hu) := by
    intro S hS
    have F := layout_of_points hW hK0 (dvd_mul_left d B) (dvd_mul_of_dvd_left heven d)
      hAH hr hS
    have hs : S.card = size (n+1) D.k := by rw [hkD]; exact (mem_layouts.mp hS).2.1
    obtain ⟨U,hU,hu,h⟩ := matched Hs tune hAP cover hn' hrow hη ht hcost
      (exp_pos _) hcap' hM (mul_pos hc hh₀).le (mul_le_of_le_one_left hh₀.le hc1)
      hfew F hcA hs
    have hax : (A:ℝ) ≤ X/100 := by linarith [hAH.trans Hs.span,Hs.roomZ,Hs.X_pos]
    exact ⟨U,hU,hu,good_gaps F hU hu,solutions F hU hu hax hn' h⟩
  obtain ⟨G,hG,hg⟩ := many_vectors hban hp hK property make
  rw [hsz] at hG
  exact ⟨G,count_scaled hB hτ hd hh hcv hcount hG,
    upper_count hh hc hd (fun g h => (hg g h).1),hg⟩

end
end Goldbach.Strings
