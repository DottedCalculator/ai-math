import Analytic.Weights.RowSample

/-! # Reduction to two scalar coefficient profiles and their scale parameters -/
namespace Goldbach.Weights
open Filter Asymptotics Real _root_.Goldbach.Fourier
noncomputable section

def DesignsExist : Prop :=
  ∃ (k : ℕ) (b : ℝ) (L : ℝ → ℝ), 2 ≤ k ∧ 0 < b ∧ L =o[atTop] log ∧
    ∀ᶠ X : ℝ in atTop, ∀ A : ℕ, 0 < A → (A:ℝ) ≤ H X →
      ∃ D : Design, D.k = k ∧ D.h = ⌊b*log X⌋₊ ∧
        Setup D X (scale X) (exp (L X)) (wheel (log X) A)

theorem of_designs (h : DesignsExist) : WeightEstimates := by
  obtain ⟨k,b,L,hk,hb,hL,he⟩ := h
  refine ⟨k,b,18,L,hk,hb,by norm_num,hL,?_⟩
  intro η hη
  filter_upwards [he, tendsto_log_atTop.eventually (eventually_tolerable hη)]
    with X hx ht hap d A S F hA
  obtain ⟨D,hd,hh,hs⟩ := hx A F.Dpos hA
  have htol : Tolerable D.x η := hs.logX.symm ▸ ht
  have hr := hs.rows hap F (dvd_mul_right A _) hA
  have hu := hs.third hη htol
  rw [hd, hh] at hr
  rw [hh] at hu
  exact ⟨hr,hu⟩

end
end Goldbach.Weights
