import Analytic.Shared.Lengths

/-! # Common first pairs for up to X^(1/65536) targets -/
namespace Goldbach.Shared
open Real Filter Finset
noncomputable section

variable {X c M w : ℝ} {g : ℕ}

/-- Take a union of the small failure sets, without changing the
distribution when the target changes. -/
theorem Pool.common (U : Pool X c M w g) (T : Finset ℕ)
    (hT : ∀ N ∈ T, Target X N) (ht : (T.card:ℝ)*w ≤ 1/2) :
    Many M (fun p => FirstPair X c g p ∧ ∀ N ∈ T, Complete X c M g N p) := by
  classical
  let ok := fun i => ∀ N ∈ T, Complete X c M g N (i+U.offset)
  let good := fun i => if ok i then (1:ℝ) else 0
  let bad := fun N i => if ¬Complete X c M g N (i+U.offset) then (1:ℝ) else 0
  have fail (N : ℕ) (hn : N ∈ T) : U.μ.avg (bad N) ≤ w := by
    have h := U.fails N (hT N hn)
    rw [Mass.restrict_total] at h
    simpa [Mass.avg,bad,mul_ite] using h
  have hbad : ∑ N ∈ T, U.μ.avg (bad N) ≤ 1/2 := by
    apply (sum_le_sum fail).trans
    rw [sum_const,nsmul_eq_mul]
    exact ht
  have hon (i : ℕ) (_ : i ∈ U.μ.carrier) : 1 ≤ good i + ∑ N ∈ T, bad N i := by
    have hnn : ∀ N ∈ T, 0 ≤ bad N i := fun N _ => by unfold bad; split <;> norm_num
    by_cases h : ok i
    · exact le_add_of_le_of_nonneg (by simp [good,h]) (sum_nonneg hnn)
    have h' := h
    unfold ok at h'
    push Not at h'
    obtain ⟨N,hN,he⟩ := h'
    rw [show good i = 0 from ite_eq_right h,zero_add]
    exact le_trans (by simp [bad,he] : 1 ≤ bad N i) (single_le_sum hnn hN)
  have hgood := U.μ.avg_mono hon
  rw [Mass.avg_const,U.prob,Mass.avg_add,Mass.avg_sum] at hgood
  have hm := Mass.many_above (f:=good) U.prob U.atoms U.cap_pos zero_lt_one
    (fun i _ => by dsimp only [good]; split <;> norm_num) le_rfl
    (by linarith [U.size] : 0 + M*(U.cap*1) ≤ U.μ.avg good)
  apply hm.map (· + U.offset) _ (fun _ _ _ _ => Nat.add_right_cancel)
  intro i hi
  refine ⟨U.pair _ hi.1,?_⟩
  have h : 0 < good i := hi.2
  exact of_not_not fun hn => by simp [good,show ¬ok i from hn] at h

/-- The common-pair claim of the abstract, strengthened by allowing d.
The two lower bounds are near-linear in the sense of Theorem 1. -/
def Simultaneous : Prop :=
  ∃ (c K : ℝ) (M : ℝ → ℝ), 0 < c ∧ 0 < K ∧ NearLinear M ∧
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ c*H X →
      ∃ G : Finset ℕ, DivisibleLengths X c K d G ∧ ∀ g ∈ G,
        ∀ T : Finset ℕ, (T.card:ℝ) ≤ X ^ (1/65536:ℝ) → (∀ N ∈ T, Target X N) →
          Many (M X) (fun p => FirstPair X c g p ∧
            ∀ N ∈ T, Many (M X) (fun qr : ℕ × ℕ => Witness X c N g p qr.1 qr.2))

theorem simultaneous (h : Pools) : Simultaneous := by
  obtain ⟨c,K,M,hc,hK,hM,hp⟩ := h
  refine ⟨c,K,M,hc,hK,hM,?_⟩
  filter_upwards [hp,threshold_top.eventually (eventually_ge_atTop 2)]
    with X hs hx d hd hD
  obtain ⟨G,hG,hg⟩ := hs d hd hD
  refine ⟨G,hG,?_⟩
  intro g h T hT hgood
  obtain ⟨U⟩ := hg g h
  apply U.common T hgood
  have hx0 : 0 < threshold X := by linarith
  change (T.card:ℝ) ≤ threshold X at hT
  rw [loss,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end
end Goldbach.Shared
