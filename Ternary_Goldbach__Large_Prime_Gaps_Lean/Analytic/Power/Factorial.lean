import Analytic.Power.Engine
import Analytic.Power.Divisibility
import Analytic.Power.Smooth
import Analytic.Power.Cover
import Goldbach.Power.Collect
import Analytic.Triple.Factorial

/-! # Corollary 26 with the count from §1.1 -/
namespace Goldbach.Power
open Real Filter Finset Weights Triple Sharp
noncomputable section

def Factorial : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ ν : ℝ, 0 ≤ ν → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, let N := n.factorial+3;
      ∃ G : Finset ℕ, Triple.Lengths (H N) c G ∧ ∀ g ∈ G,
        g^b ∣ n.factorial ∧ Triples N (c*H N) (quantity ν N) N g (Congruences b g)

theorem factorial (hap : SmallModulusPNT) : Power.Factorial := by
  intro b hb ν hν
  obtain ⟨p,hp⟩ := exists_nat_gt (ν+4)
  have hp₄ : 4 ≤ p := by exact_mod_cast (show (4:ℝ) ≤ p by linarith)
  have hp' : 2 ≤ p := by omega
  obtain ⟨k,hk,he⟩ := Power.engine hb hap hp' (show ν+2 ≤ p by linarith)
  obtain ⟨C⟩ := schedule hk hb
  obtain ⟨τ,ht,hτ,hcover⟩ := Power.full_cover (b:=b) hp' (C.K+1) shiftFraction_pos
  let c := C.fraction τ
  let N := factTarget
  have hx := tendsto_log_atTop.comp fact_increases
  have hY := tendsto_H.comp fact_increases
  refine ⟨c,C.fraction_pos ht,?_⟩
  filter_upwards [fact_increases.eventually (he C.K),hx.eventually hcover,
    fact_increases.eventually (few_large_factors (Nat.mul_pos C.pos C.fpos) hp'),
    hY.eventually (C.intervals ht),hY.eventually (eventually_gt_atTop 0),
    modulus_bounds C hp₄,hx.eventually (eventual_cutoff hp'),screen_below,eventually_ge_atTop (2:ℕ)]
    with n hengine hcov hpr hinterval hpos hbounds hcut hscreen hn
  let X : ℝ := N n
  have hx₀ : 0 < X := by unfold X N factTarget; positivity
  have htgt : Target X (N n) := ⟨fact_odd hn,le_rfl,by change X ≤ 5*X/4; linarith⟩
  have hn₂ : 2 ≤ N n := by unfold N factTarget; omega
  have hy : 0 < H X := hpos
  obtain ⟨m,hm⟩ := hinterval
  have hmax := hm.upper.trans (mul_le_of_le_one_left hy.le hτ)
  apply C.collect hm hτ hy (hpr _ hmax)
  intro t ht' hsm
  let Y := C.modulus t
  let A := C.diameter t
  let q := Sharp.wheel p (log X) Y
  have h₁ := hm.first.trans (mem_Icc.mp ht').1
  have h₂ := hm.pos.trans_le (mem_Icc.mp ht').1
  have hy₀ : 0 < Y := C.mod_pos h₁ h₂
  obtain ⟨ha,ha'⟩ := C.bounds hm ht'
  have ha₀ : (A:ℝ) ≤ H X := ha'.trans (mul_le_of_le_one_left hy.le hτ)
  obtain ⟨hlog,hperm,hdiv⟩ := hbounds t h₁ h₂ ha₀ hsm
  have hgrid := C.system t h₁
  have hcuts : cut p (log X) ≤ screen (log X) := by
    exact Nat.floor_mono (div_le_div_of_nonneg_left hcut.pos.le (sq_pos_of_pos hcut.logs_pos)
      (pow_le_pow_right₀ (le_trans (by norm_num : (1:ℝ) ≤ 12) hcut.logs) hp'))
  have hqd : q ∣ Goldbach.wheel (log X) Y :=
    Nat.mul_dvd_mul_left _ (primorial_dvd_primorial hcuts)
  have hN := fun r hr h => factorial_class hdiv hscreen r hr (dvd_trans h hqd)
  have hc := hcov A ha ha' Y hy₀ hlog (N n) hN k C.G _ _ (C.size t) hgrid
    (fun _ h => C.contains h)
  have hgap : c * H X < t := hm.gap.trans_le (Nat.cast_le.mpr (mem_Icc.mp ht').1)
  obtain ⟨e,he',hh⟩ := hengine _ htgt hn₂ A Y C.G (C.common t) ha₀ hperm _ _
    (C.size t) hgrid (C.frame h₁ hsm) (fun _ h => C.contains h)
    (fun _ h => Nat.add_modEq_right_iff.mpr ((C.contains h).trans hdiv))
    hc _ (C.apart h₁ hgap) (hgap.trans_le (Nat.cast_le.mpr (C.lower t)))
  exact ⟨e,he',(C.contains he').trans hdiv,hh⟩

end
end Goldbach.Power
