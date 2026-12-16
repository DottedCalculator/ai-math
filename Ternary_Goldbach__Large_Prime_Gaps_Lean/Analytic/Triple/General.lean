import Analytic.Triple.Lengths
import Analytic.PreSieve

/-! # The three-pair result for arbitrary sufficiently large odd targets -/
namespace Goldbach.Triple
open Real Filter Finset Weights
noncomputable section

lemma compare_lengths : ∀ᶠ X : ℝ in atTop, H₀ X ≤ H X := by
  filter_upwards [large_logs,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually
      ((isLittleO_pow_log_id_atTop (n:=2)).bound zero_lt_one)]
    with X hl hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hl
  change ‖log (log (log X))^2‖ ≤ 1 * ‖log (log X)‖ at hh
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ log (log X)),
    abs_of_nonneg (sq_nonneg _),one_mul] at hh
  unfold H₀ H
  dsimp only
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ log X * log (log X) * log (log X) := by gcongr
    _ = log X * log (log X)^2 := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h₄

lemma sparse_interval {A q J : ℕ} (h : ∀ b : ℕ, (roughOffsets q b (4*A+1)).card ≤ J)
    (a : ℕ) : Sparse A q a J := by
  intro x hx _
  apply le_trans _ (h (x-2*A))
  apply card_le_card_of_injOn (fun n => n-(x-2*A))
  · intro n hn
    obtain ⟨hm,hcop⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by rwa [Nat.add_sub_of_le hl]⟩
  intro i hi j hj he
  have h₁ := (mem_Icc.mp (mem_filter.mp hi).1).1
  have h₂ := (mem_Icc.mp (mem_filter.mp hj).1).1
  dsimp at he
  omega

theorem small_classes :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ᶠ X : ℝ in atTop,
      ∀ N : ℕ, Target X N → ∀ K : ℕ, 2 ≤ K → ∀ j : ℕ, 0 < j →
        (widthMax K j:ℝ) ≤ τ*H₀ X →
        Classes N (widthMax K j) (wheel (log X) (widthMax K j))
          ⌊shiftFraction*log X⌋₊ (positions (stretch K j) K) := by
  obtain ⟨c,hc,hh⟩ := third_screen (fun _ => Analytic.cutoff_bound) _ shiftFraction_pos
  let τ := min 1 (c/2)
  have ht : 0 < τ := lt_min zero_lt_one (by positivity)
  refine ⟨τ,ht,min_le_left ..,?_⟩
  filter_upwards [hh,tendsto_H₀.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (2:ℝ)] with X hl hp hx N hn K hk j hj hA
  let A := widthMax K j
  let q := wheel (log X) A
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

theorem general (e : Engine) : ThreePairs := by
  obtain ⟨K,M,hK,hM,he⟩ := e
  obtain ⟨τ,ht,hτ,hclasses⟩ := small_classes
  refine ⟨proportion τ K,M,proportion_pos ht K,hM,?_⟩
  have h : ∀ᶠ X : ℝ in atTop, ∀ N, Target X N →
      ∃ G, Lengths (H₀ X) (proportion τ K) G ∧ ∀ g ∈ G,
        Triples X (proportion τ K * H₀ X) (M X) N g (fun _ _ _ => True) := by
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
    obtain ⟨g,hg,hl,hu,_,hw⟩ := hengine N hn _ _ (step hK hj0) hA
      (hcls _ hn K hK _ hj0 hupper) _ (h.gap _ hj)
    exact ⟨g,hg,hl,hu,hw⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hh ho
  exact hh N ⟨ho,le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) N]⟩

end
end Goldbach.Triple
