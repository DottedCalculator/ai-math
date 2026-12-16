import Analytic.Triple.General
import Analytic.Triple.FullScale
import Analytic.Strings.Positions
import Goldbach.Triple.Factorial

/-! # The case N = n! + 3 at the full gap scale H -/
namespace Goldbach.Triple
open Real Filter Finset Weights
noncomputable section

variable {K u m j n : ℕ} {Y τ : ℝ}

lemma screen_below :
    ∀ᶠ n : ℕ in atTop, screen (log (factTarget n)) ≤ n := by
  have ht := tendsto_log_atTop.comp fact_increases
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually (eventually_gt_atTop 0),
    ht.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 16))]
    with n hn hx hl
  let x := log (factTarget n)
  change 16 ≤ log x at hl
  have hu : x ≤ 2*n*log x := fact_upper hn rfl hl
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (screen_upper (show 0 ≤ x from hx.le)).trans
  rw [div_le_iff₀ (by positivity)]
  exact hu.trans (by
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _))

lemma modulus_smooth (hB : fixed K ≤ u) (h : SmoothAt u j) : SmoothAt u (widthMax K j) := by
  intro p hp hd
  have he : p ∣ fixed K → p ≤ u := fun h => (Nat.le_of_dvd (fixed_pos K) h).trans hB
  rcases hp.dvd_mul.mp hd with h'|h'
  · exact (hp.dvd_mul.mp h').elim he (h p hp)
  exact he h'

lemma many_smooth (hm : 8 ≤ m)
    (hp : (∑ p ∈ primeSlice u (2*m), 1/(p:ℝ)) ≤ 1/8) :
    ∃ T ⊆ Icc m (2*m), m ≤ 2*T.card ∧ ∀ j ∈ T, SmoothAt u j := by
  classical
  let Z := Strings.forbidden u (2*m) 1
  have he : Z.card * (4*1) ≤ 2*m :=
    Strings.forbidden_size (by decide) (by omega) (by simpa using hp)
  refine ⟨Icc m (2*m) \ Z,sdiff_subset,?_,?_⟩
  · have h := card_le_card_sdiff_add_card (s:=Icc m (2*m)) (t:=Z)
    rw [Nat.card_Icc] at h
    omega
  intro j hj p hpr hd
  obtain ⟨hj,hout⟩ := mem_sdiff.mp hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  by_contra! hb
  have hj0 : 0 < j := by omega
  have hin := mem_primeSlice.mpr ⟨hpr,hb,(Nat.le_of_dvd hj0 hd).trans hu⟩
  exact hout (mem_union_right _ (mem_biUnion.mpr
    ⟨p,hin,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj0,hu⟩,hd⟩⟩))

lemma factorial_class {A : ℕ} (h : A ∣ n.factorial)
    (hu : screen (log (factTarget n)) ≤ n) :
    ∀ p : ℕ, p.Prime → p ∣ wheel (log (factTarget n)) A → factTarget n ≡ 3 [MOD p] := by
  intro p hp hd
  apply Nat.add_modEq_right_iff.mpr
  rcases hp.dvd_mul.mp hd with h₁|h₁
  · exact h₁.trans h
  exact Nat.dvd_factorial hp.pos ((hp.dvd_primorial_iff.mp h₁).trans hu)

lemma full_length {X R M : ℝ} {g : ℕ} (hd : g ∣ n.factorial)
    (h : Triples X R M (factTarget n) g (fun _ _ _ => True)) :
    Triples X R M (factTarget n) g (allOne g) := by
  have he : factTarget n ≡ 3 [MOD g] := Nat.add_modEq_right_iff.mpr hd
  exact h.mono fun _ hp => hp.mono fun _ hv => ⟨hv.1,hv.1.all_one he⟩

theorem factorial (e : Engine) : FactorialPairs := by
  obtain ⟨K,M,hK,hM,he⟩ := e
  obtain ⟨τ,ht,hτ,hcover⟩ := full_cover (K+1) shiftFraction_pos
  let c := proportion τ K
  have hc : 0 < c := proportion_pos ht K
  have hB := fixed_pos K
  let N := factTarget
  have hscreen := tendsto_screen.comp (tendsto_log_atTop.comp fact_increases)
  have hY := tendsto_H.comp fact_increases
  refine ⟨c,M,hc,hM,?_⟩
  filter_upwards [fact_increases.eventually he,
    (tendsto_log_atTop.comp fact_increases).eventually hcover,
    fact_increases.eventually (Strings.few_large_factors (show 0 < 1 by decide)),
    hY.eventually (eventually_ge_atTop (4*(fixed K:ℝ)^2/τ)),
    hY.eventually (eventually_ge_atTop (8/c)),
    hY.eventually (eventually_gt_atTop 0),
    hscreen.eventually (eventually_ge_atTop (fixed K:ℝ)),
    factorial_divisors,screen_below,eventually_ge_atTop (2:ℕ)]
    with n hengine hcov hpr hlarge hmany hpos hfixed hdiv hscreen hn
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
  let q := wheel (log X) A
  have hb : fixed K ≤ u := Nat.cast_le (α:=ℝ) |>.mp hfixed
  have hA := width_pos K hj0
  have hlow := hs.low _ (hT hj)
  have hupp := hs.high _ (hT hj)
  have hmax := hupp.trans (mul_le_of_le_one_left h₀.le hτ)
  have hd : A ∣ n.factorial := hdiv A hA hmax (modulus_smooth hb (hsm _ hj))
  have hn2 : 2 ≤ N n := by unfold N factTarget; omega
  obtain ⟨a,ha,⟨P⟩⟩ := fixed_plan hK hj0 hn2 htgt.1 q
  have hsizes := (positions_card (stretch_pos K hj0) K).le
  have hclasses := hcov A hlow hupp (N n) a (factorial_class hd hscreen) ha _ hsizes P
  obtain ⟨g,hg,hl,hu,hgA,h⟩ := hengine (N n) htgt _ A (step hK hj0) hmax
    hclasses _ (hs.gap _ (hT hj))
  have hg' := hgA.trans hd
  exact ⟨g,hg,hl,hu,hg',full_length hg' h⟩

end
end Goldbach.Triple
