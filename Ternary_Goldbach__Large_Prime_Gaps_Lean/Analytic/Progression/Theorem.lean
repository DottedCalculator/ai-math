import Analytic.Progression.Cover
import Analytic.Sharp.General

/-! # The single-target conclusion of Theorem 22 under condition (1.7) -/
namespace Goldbach.Progression
open Real Filter Finset Weights Triple Sharp
noncomputable section

def Large : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ν : ℝ, 0 ≤ ν → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N : ℕ in atTop, Odd N → Condition A ν N →
      ∃ G : Finset ℕ, Triple.Lengths (H N) c G ∧ ∀ g ∈ G,
        Triples N (c*H N) (quantity ν N) N g (fun _ _ _ => True)

theorem large (hap : SmallModulusPNT) : Large := by
  intro A hA ν hν
  obtain ⟨p,hp⟩ := exists_nat_gt (ν+2)
  have hp' : 2 ≤ p := by exact_mod_cast (show (2:ℝ) ≤ p by linarith)
  obtain ⟨K,hK,he⟩ := Sharp.engine hap hp' hp.le
  obtain ⟨τ,ht,hτ,hcover⟩ := Progression.full_cover hA hp.le hp' (K+1) shiftFraction_pos
  have hY := tendsto_H.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨proportion τ K,proportion_pos ht K,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,hcover,
    hY.eventually (eventually_gt_atTop 0),
    hY.eventually (eventually_ge_atTop (4*(fixed K:ℝ)^2/τ)),
    eventually_ge_atTop (2:ℕ)] with N hengine hcls hh hl hn ho hN
  have htarget : Target N N := ⟨ho,le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) N]⟩
  obtain ⟨m,hs⟩ := scales K ht hl
  have hcard : m ≤ 2*(Icc m (2*m)).card := by rw [Nat.card_Icc]; omega
  apply collect hs hτ hh (Subset.refl _) hcard
  intro j hj
  have hj₀ := hs.pos.trans_le (mem_Icc.mp hj).1
  let d := widthMax K j
  let q := Sharp.wheel p (log N) d
  obtain ⟨a,ha,⟨P⟩⟩ := fixed_plan hK hj₀ hn ho q
  have hupper := hs.high j hj
  have hd := hupper.trans (mul_le_of_le_one_left hh.le hτ)
  have hc := hcls hN d (hs.low j hj) hupper a ha _
    (positions_card (stretch_pos K hj₀) K).le P
  obtain ⟨g,hg,hl,hu,_,hw⟩ := hengine N htarget _ _ (Triple.step hK hj₀) hd hc _ (hs.gap j hj)
  exact ⟨g,hg,hl,hu,hw⟩

end
end Goldbach.Progression
