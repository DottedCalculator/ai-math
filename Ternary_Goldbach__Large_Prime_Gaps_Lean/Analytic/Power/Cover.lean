import Analytic.Sharp.Cover
import Goldbach.Power.Pinned

/-! # Covering the three windows with the gap primes reserved -/
namespace Goldbach.Power
open Real Filter Finset Triple Sharp Translation LongGapsBetweenPrimes
noncomputable section

variable {x τ α : ℝ} {A Y p b : ℕ}

lemma pinned_cost (h : SizeData x A) (ht : 0 < τ) (ha : (A:ℝ) ≤ τ*span x)
    (hz : 4 * log (log x) ≤ coverLogZ x) (hy : 0 < Y) (hlog : log Y ≤ log x ^ 2) :
    ((pinned (6*(2*A)) Y (coverZ x)).card:ℝ) ≤ 48*τ*x := by
  have h₀ := h.log_pos
  have hx := h.x_pos
  have hl := h.logs
  have hlow : log x ^ 4 ≤ exp (coverLogZ x) := by
    rw [← exp_log (by positivity : 0 < log x ^ 4),exp_le_exp,log_pow]
    simpa using hz
  have h4 : (12:ℝ)^4 ≤ log x^4 := by gcongr
  have hround : exp (coverLogZ x) < (coverZ x:ℝ)+1 := Nat.lt_floor_add_one _
  have hz' : log x ^ 4 / 2 ≤ (coverZ x:ℝ) := by linarith
  have hz₀ : 0 < coverZ x := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hz')
  have hA := ha.trans (mul_le_mul_of_nonneg_left (span_upper hx.le h.logs₂) ht.le)
  apply (pinned_bound _ hy hz₀).trans
  push_cast
  calc
    _ ≤ 2*log x^2 * (6*(2*(τ*(x*log x^2))) / (log x^4/2)) := by gcongr
    _ = _ := by field_simp; ring

theorem full_cover (hp : 2 ≤ p) (K : ℕ) (hα : 0 < α) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ᶠ x : ℝ in atTop,
      ∀ A : ℕ, τ*span x/4 ≤ A → (A:ℝ) ≤ τ*span x →
      ∀ Y : ℕ, 0 < Y → log Y ≤ log x^2 →
      ∀ N : ℕ, (∀ r : ℕ, r.Prime → r ∣ Sharp.wheel p x Y → N ≡ 3 [MOD r]) →
      ∀ k G : ℕ, ∀ (S : Finset ℕ) (E : Finset Route),
        S.card ≤ K → Grid k b G S E → (∀ e ∈ E, e.g^b ∣ Y) →
          Accepted N b A (Sharp.wheel p x Y) ⌊α*x⌋₊ S E := by
  obtain ⟨τ,ht,ht',hτ,h⟩ := cover_budget hp K (show 0 < α/2 by positivity)
    (show 0 < α/96 by positivity)
  refine ⟨τ,ht,ht',?_⟩
  filter_upwards [h] with x h' A hl hu Y hy hy' N hn k G S E hs hg he
  obtain ⟨hA,hz,hzu,hc⟩ := h' A hl hu
  obtain ⟨hz256,_,_,hzA,_⟩ := Analytic.z_parameters hA hz
  have hq : 0 < Sharp.wheel p x Y := Nat.mul_pos hy (primorial_pos _)
  have hs' : 3*S.card ≤ cutoff (3*K) := by unfold cutoff; omega
  have hlog := log_natCast_nonneg (coverZ x)
  obtain ⟨P⟩ := local_exists hg hq hn
  apply reserve (by omega : 2 ≤ coverZ x) hzA hzu hq hy (dvd_mul_right ..) he
    (fun _ h h' => dvd_mul_of_dvd_right (h.dvd_primorial_iff.mpr h') _) hn P
    (by positivity) (Analytic.cutoff_bound hz256) hs' hc
  apply Nat.le_floor
  rw [Nat.cast_add]
  have hx := hA.x_pos
  have h₁ := pinned_cost hA ht hu hz hy hy'
  have h₂ := Nat.floor_le (show 0 ≤ α/2*x by positivity)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hτ hx.le]

end
end Goldbach.Power
