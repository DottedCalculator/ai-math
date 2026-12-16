import Goldbach.Triple.ThreeWindows
import Analytic.PreSieve

/-! # Simultaneous pre-sieving on the scale H -/
namespace Goldbach.Triple
open Finset Filter Real LongGapsBetweenPrimes Translation
noncomputable section

theorem full_cover (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ᶠ x : ℝ in atTop,
      ∀ A : ℕ, τ*span x/4 ≤ A → (A:ℝ) ≤ τ*span x →
      ∀ N a : ℕ, (∀ p : ℕ, p.Prime → p ∣ wheel x A → N ≡ 3 [MOD p]) →
      Signs N A a → ∀ S : Finset ℕ, S.card ≤ k →
      Plan N A (wheel x A) a S → Classes N A (wheel x A) ⌊b*x⌋₊ S := by
  let κ := 3*k
  let τ := min (1/2) (b/(16 * Analytic.expense κ))
  have he := Analytic.expense_pos κ
  have ht : 0 < τ := lt_min (by norm_num) (by positivity)
  have ht' : τ ≤ 1/2 := min_le_left ..
  have hτ : 4*(Analytic.expense κ * (2*τ)) ≤ b/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16 * Analytic.expense κ)).mp
      (min_le_right (1/2) (b / (16 * Analytic.expense κ)))
    unfold τ; linarith
  refine ⟨τ,ht,by linarith,?_⟩
  filter_upwards [size_data (show 0 < τ/4 by positivity),Analytic.pi_upper,
    eventually_smooth_count,eventually_cover_parameters,
    eventually_ge_atTop (2/b),eventually_gt_atTop (0:ℝ)]
    with x hsz hπ hsm hpar hbig hx A hl hu N a hN ha S hs P
  have hsp : 0 ≤ span x := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hu) ht
  have hA := hsz A (by linarith) (hu.trans (mul_le_of_le_one_left hsp (by linarith)))
  let D := 2*A
  have hD : (D:ℝ) ≤ (2*τ)*span x := by unfold D; push_cast; linarith
  have h := hsz D (by unfold D; push_cast; linarith)
    (hD.trans (mul_le_of_le_one_left hsp (by linarith)))
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := hpar
  obtain ⟨hz256,_,hzu,hzA,_⟩ := Analytic.z_parameters hA hz
  have h6 : x ≤ (↑(6*D:ℕ):ℝ) := by push_cast; linarith [h.low]
  have hcount : ((Translation.smooth (6*D) (coverZ x)).card:ℝ) ≤ ((6*D:ℕ):ℝ)/log x^3 := by
    classical
    exact hsm _ h6 _ (filter_subset ..) (fun _ hm => (mem_filter.mp hm).2)
  have hlog := log_natCast_nonneg (coverZ x)
  have hq : 0 < wheel x A := Nat.mul_pos hA.pos (primorial_pos _)
  have hs' : 3*S.card ≤ cutoff κ := by unfold cutoff κ; omega
  apply coordinated (by omega : 2 ≤ coverZ x) hzA hzu hq (dvd_mul_right ..)
    (fun _ hp h => dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr h) _)
    hN P ha (by positivity) (Analytic.cutoff_bound hz256) hs'
  have hb' := Analytic.expense_bound (k:=κ) h (by positivity : 0 < 2*τ) hD hz hπ hcount
  unfold allowance
  apply (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have := (div_le_iff₀ hb).mp hbig
  linarith only [this,Nat.lt_floor_add_one (b*x),mul_le_mul_of_nonneg_right hτ hx.le]

end
end Goldbach.Triple
