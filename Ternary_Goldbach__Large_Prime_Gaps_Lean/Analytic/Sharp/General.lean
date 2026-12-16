import Analytic.Sharp.Engine
import Analytic.Triple.General

/-! # The quantitative three-pair bound for odd integers -/
namespace Goldbach.Sharp
open Real Filter Finset Weights Triple
noncomputable section

variable {p : ℕ} {ν : ℝ}

theorem cutoff_survivors (hp : 2 ≤ p) {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ Q a : ℕ, primorial (cut p (log X)) ∣ Q →
      (roughOffsets Q a (2*⌊c*H₀ X⌋₊+1)).card ≤ ⌊b*log X⌋₊ := by
  let c := b/136
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  suffices atx : ∀ᶠ x : ℝ in atTop, ∀ Q a : ℕ, primorial (cut p x) ∣ Q →
      (roughOffsets Q a (2*⌊c*(x*log x)⌋₊+1)).card ≤ ⌊b*x⌋₊ from
    tendsto_log_atTop.eventually atx
  filter_upwards [(cut_top p).eventually (eventually_ge_atTop 256),
    eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop (136/b)),
    eventual_cutoff hp] with x hu hx hb' hh Q a hQ
  have hxu : 256 ≤ cut p x := by exact_mod_cast hu
  have hx0 := hh.pos
  have hl0 := hh.logs_pos
  have hbig : 136 ≤ log x * b := (div_le_iff₀ hb).mp hb'
  have hfloor := Nat.floor_le (show 0 ≤ c*(x*log x) by positivity)
  apply Nat.le_floor
  refine (rough_interval a _ (by omega : 1 < cut p x) hQ (Analytic.cutoff_bound hxu)).trans ?_
  rw [div_le_iff₀ (by linarith [hh.height])]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left hh.height (by positivity : 0 ≤ b*x))
  unfold c at hfloor
  linarith only [mul_le_mul_of_nonneg_right hbig hx0.le,hh.small,hx,hfloor]

theorem small_classes (hp : 2 ≤ p) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ᶠ X : ℝ in atTop,
      ∀ N : ℕ, Target X N → ∀ K : ℕ, 2 ≤ K → ∀ j : ℕ, 0 < j →
        (widthMax K j:ℝ) ≤ τ*H₀ X →
        Classes N (widthMax K j) (Sharp.wheel p (log X) (widthMax K j))
          ⌊shiftFraction*log X⌋₊ (positions (stretch K j) K) := by
  obtain ⟨c,hc,hh⟩ := cutoff_survivors hp shiftFraction_pos
  let τ := min 1 (c/2)
  have ht : 0 < τ := lt_min zero_lt_one (by positivity)
  refine ⟨τ,ht,min_le_left ..,?_⟩
  filter_upwards [hh,tendsto_H₀.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (2:ℝ)] with X hl hp hx N hn K hk j hj hA
  let A := widthMax K j
  let q := Sharp.wheel p (log X) A
  have ha : (A:ℝ) ≤ c/2*H₀ X :=
    hA.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hp.le)
  have hw : 2*A ≤ ⌊c*H₀ X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hu : ∀ a : ℕ, Sparse A q a ⌊shiftFraction * log X⌋₊ := by
    apply sparse_interval
    intro b
    apply le_trans _ (hl q b (dvd_mul_left ..))
    exact card_le_card (filter_subset_filter _ (range_mono (by omega)))
  have hq : 0 < q := Nat.mul_pos (width_pos K hj) (primorial_pos _)
  obtain ⟨z,hz,⟨P⟩⟩ := fixed_plan hk hj (hn.two_le hx) hn.1 q
  exact P.classes hq (dvd_mul_right ..) hz (fun a _ => hu a) (fun a _ => hu a) (fun a _ => hu a)

theorem general (hap : SmallModulusPNT) : Sharp.General := by
  intro ν hν
  obtain ⟨p,hp⟩ := exists_nat_gt (ν+2)
  have hp' : 2 ≤ p := by exact_mod_cast (show (2:ℝ) ≤ p by linarith)
  have e := Sharp.engine hap hp' hp.le
  obtain ⟨K,hK,he⟩ := e
  obtain ⟨τ,ht,hτ,hclasses⟩ := small_classes hp'
  refine ⟨proportion τ K,proportion_pos ht K,?_⟩
  have h : ∀ᶠ X : ℝ in atTop, ∀ N, Target X N →
      ∃ G, Triple.Lengths (H₀ X) (proportion τ K) G ∧ ∀ g ∈ G,
        Triples X (proportion τ K * H₀ X) (quantity ν X) N g (fun _ _ _ => True) := by
    filter_upwards [he,hclasses,compare_lengths,tendsto_H₀.eventually (eventually_gt_atTop 0),
      tendsto_H₀.eventually (eventually_ge_atTop (4*(fixed K:ℝ)^2/τ))]
      with X hengine hcls hc hh hl N hn
    obtain ⟨n,h⟩ := scales K ht hl
    have hcard : n ≤ 2 * (Icc n (2*n)).card := by rw [Nat.card_Icc]; omega
    apply collect h hτ hh (Subset.refl _) hcard
    intro j hj
    have hj0 := h.pos.trans_le (mem_Icc.mp hj).1
    have hupper := h.high _ hj
    have hA := hupper.trans ((mul_le_of_le_one_left hh.le hτ).trans hc)
    obtain ⟨g,hg,hl,hu,_,hw⟩ := hengine N hn _ _ (Triple.step hK hj0) hA
      (hcls _ hn K hK _ hj0 hupper) _ (h.gap _ hj)
    exact ⟨g,hg,hl,hu,hw⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hh ho
  exact hh N ⟨ho,le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) N]⟩

end
end Goldbach.Sharp
