import Analytic.Strings.Rows
import Goldbach.Strings.Classes

/-! # A common choice of marked positions and the isolated third prime -/
namespace Goldbach.Strings
open Finset Weights Real _root_.Goldbach.Fourier
noncomputable section

variable {D : Design} {X Z V M c K η : ℝ} {Q d A N n : ℕ} {S : Finset ℕ}

theorem matched (H : Setup D X Z V Q) (tune : Tuned (n+1) D X Q) (hap : APAt X)
    (hcov : Cover A Q D.h (size (n+1) D.k)) (hN : Target X N)
    (hK : RowConstant K) (hη : 0 < η) (ht : Tolerable D.x η)
    (hcost : η * ((scaleK D.k:ℝ)^3 * (18*K)) ≤ 1/8)
    (hV : 0 < V) (hcap : V * (scaleK D.k:ℝ)^3 ≤ Z)
    (hM : M * (cap D.k X V * V) ≤ 1/4)
    (hc : 0 ≤ c*H₀ X) (hc' : c*H₀ X ≤ H₀ X)
    (few : FewNeighbours Q D.h (c * H₀ X))
    (F : Layout X c d A Q S) (hr : c * Goldbach.H X < A)
    (hsize : S.card = size (n+1) D.k) :
    ∃ U ⊆ S, U.card = n+1 ∧ Matches X c M d N U := by
  have hq : (Q:ℝ) ≤ X/100 := by linarith [H.roomQ,H.X_pos]
  have hx := H.X_pos
  obtain ⟨a,b,hs,hs',hall,hall',hj,ha,hb⟩ :=
    F.classes hsize hcov hN (by linarith [H.margin.x])
  obtain ⟨U,hU,hu,⟨f,hf⟩,⟨g,hg⟩⟩ :=
    both H tune hap F.toRowFrame hcov.multiple F.short F.separated hr hsize.ge hs hall hs' hall'
  obtain ⟨μ,hμ,htf⟩ := hf.dominated
  obtain ⟨ν,hν,htg⟩ := hg.dominated
  let P := ThirdLine Q a b N H.qpos
  obtain ⟨W,hw⟩ := H.third hη ht P rfl (Nat.mod_lt _ H.qpos) (third_class H.qpos hj)
    _ hc hc' few
  have hle : cap D.k X V ≤ Z/X := by
    rw [cap,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcap hx.le
  obtain ⟨L⟩ := mix_of_minorant H.margin hap H.qpos hq hN hK (by norm_num : (0:ℝ)<18) hμ hν
    htf htg (fun _ hi => (hf.atom _ hi).trans hle) (fun _ hi => (hg.atom _ hi).trans hle)
    hf.band hg.band hη.le hcost hw
  have hk := scaleK_pos (show 0 < D.k by have := H.kpos; omega)
  have hc₀ : 0 < cap D.k X V := by unfold cap; positivity
  have hd := F.multiple_d.trans hcov.multiple
  refine ⟨U,hU,hu,?_⟩
  apply (L.many htf.prob htg.prob hf.atom hg.atom hc₀ hV hM).mono
  intro x h
  refine ⟨⟨(hf.band x h.1).1,((hf.band x h.1).2.of_dvd hd).trans ha,
    hf.block _ h.1⟩,h.2.mono ?_⟩
  intro y h'
  exact ⟨(hg.band _ h'.1).1,hb.transfer ((hg.band _ h'.1).2.of_dvd hd),
    hg.block _ h'.1,h'.2⟩

end
end Goldbach.Strings
