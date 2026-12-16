import Analytic.Sharp.General
import Analytic.Sharp.Cover
import Analytic.Triple.Factorial

/-! # The quantitative three-pair bound for n! + 3 -/
namespace Goldbach.Sharp
open Real Filter Finset Weights Triple
noncomputable section

theorem factorial (hap : SmallModulusPNT) : Sharp.Factorial := by
  intro ν hν
  obtain ⟨p,hp⟩ := exists_nat_gt (ν+2)
  have hp' : 2 ≤ p := by exact_mod_cast (show (2:ℝ) ≤ p by linarith)
  obtain ⟨K,hK,he⟩ := Sharp.engine hap hp' hp.le
  obtain ⟨τ,ht,hτ,hcover⟩ := Sharp.full_cover hp' (K+1) shiftFraction_pos
  let c := proportion τ K
  have hc : 0 < c := proportion_pos ht K
  have hB := fixed_pos K
  let N := factTarget
  have hscreen := tendsto_screen.comp (tendsto_log_atTop.comp fact_increases)
  have hY := tendsto_H.comp fact_increases
  refine ⟨c,hc,?_⟩
  filter_upwards [fact_increases.eventually he,
    (tendsto_log_atTop.comp fact_increases).eventually hcover,
    fact_increases.eventually (Strings.few_large_factors (show 0 < 1 by decide)),
    hY.eventually (eventually_ge_atTop (4*(fixed K:ℝ)^2/τ)),
    hY.eventually (eventually_ge_atTop (8/c)),
    hY.eventually (eventually_gt_atTop 0),
    hscreen.eventually (eventually_ge_atTop (fixed K:ℝ)),
    (tendsto_log_atTop.comp fact_increases).eventually (eventual_cutoff hp'),
    factorial_divisors,screen_below,eventually_ge_atTop (2:ℕ)]
    with n hengine hcov hpr hlarge hmany hpos hfixed hcut hdiv hscreen hn
  let X : ℝ := N n
  let u := screen (log X)
  have hx : 0 < X := by unfold X N factTarget; positivity
  have htgt : Target X (N n) := ⟨fact_odd hn,le_rfl,by change X ≤ 5*X/4; linarith⟩
  have h₀ : 0 < H X := hpos
  obtain ⟨m,hs⟩ := scales K ht (show 4*(fixed K:ℝ)^2/τ ≤ H X from hlarge)
  have hm : 8 ≤ m := by
    have he := (div_le_iff₀ hc).mp (show 8/c ≤ H X from hmany)
    have hb : 1 ≤ (fixed K:ℝ) := by exact_mod_cast hB
    have h' : 2*c*H X*fixed K ≤ m := hs.count
    have : (8:ℝ) ≤ m := by linarith [le_mul_of_one_le_right (show 0 ≤ 2*c*H X by positivity) hb]
    exact_mod_cast this
  have hm' : (↑(2*m:ℕ):ℝ) ≤ H X := by
    have hh := hs.high (2*m) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    have hd : 2*m ≤ widthMax K (2*m) :=
      (Nat.le_mul_of_pos_left _ hB).trans (Nat.le_mul_of_pos_right _ hB)
    exact (Nat.cast_le.mpr hd).trans (hh.trans (mul_le_of_le_one_left h₀.le hτ))
  have hsmall : (∑ p ∈ primeSlice u (2*m), 1/(p:ℝ)) ≤ 1/8 := by
    simpa [u,X,N] using hpr (2*m) hm'
  obtain ⟨T,hT,hcard,hsm⟩ := many_smooth hm hsmall
  apply collect hs hτ h₀ hT hcard
  intro j hj
  have hj0 := hs.pos.trans_le (mem_Icc.mp (hT hj)).1
  let A := widthMax K j
  let q := Sharp.wheel p (log X) A
  have hb : fixed K ≤ u := Nat.cast_le (α:=ℝ) |>.mp hfixed
  have hA := width_pos K hj0
  have hlow := hs.low _ (hT hj)
  have hupp := hs.high _ (hT hj)
  have hmax := hupp.trans (mul_le_of_le_one_left h₀.le hτ)
  have hd : A ∣ n.factorial := hdiv A hA hmax (modulus_smooth hb (hsm _ hj))
  have hn2 : 2 ≤ N n := by unfold N factTarget; omega
  obtain ⟨a,ha,⟨P⟩⟩ := fixed_plan hK hj0 hn2 htgt.1 q
  have hsizes := (positions_card (stretch_pos K hj0) K).le
  have hle : cut p (log X) ≤ screen (log X) :=
    Nat.floor_mono (div_le_div_of_nonneg_left hcut.pos.le (sq_pos_of_pos hcut.logs_pos)
      (pow_le_pow_right₀ (le_trans (by norm_num : (1:ℝ) ≤ 12) hcut.logs) hp'))
  have hqd : q ∣ Goldbach.wheel (log X) A :=
    Nat.mul_dvd_mul_left _ (primorial_dvd_primorial hle)
  have hclasses := hcov A hlow hupp (N n) a
    (fun r h h' => factorial_class hd hscreen r h (h'.trans hqd)) ha _ hsizes P
  obtain ⟨g,hg,hl,hu,hgA,h⟩ := hengine (N n) htgt _ A (Triple.step hK hj0) hmax
    hclasses _ (hs.gap _ (hT hj))
  have hg' := hgA.trans hd
  exact ⟨g,hg,hl,hu,hg',full_length hg' h⟩

end
end Goldbach.Sharp
