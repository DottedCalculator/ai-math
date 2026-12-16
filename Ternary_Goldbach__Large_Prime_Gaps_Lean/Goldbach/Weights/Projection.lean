import Goldbach.Weights.Price

/-!
# Evaluating one coordinate on a missed root

The constant replacing ψ at every missed prime is exactly v(p). This
gives the large multiplier at a required prime and the cancellation at
an unwanted prime, according to the sign of the coefficients.
-/
namespace Goldbach.Weights
open Finset Real
noncomputable section

def multiplier (P : Finset ℕ) (a : Family) (b R x : ℝ) :=
  ∑ s ∈ P.powerset with price b s + x ≤ R, a s * voltage s

def projected (I P : Finset ℕ) (a : Family) (b R : ℝ) (A : Flags) :=
  prodCoeff I a A * multiplier P a b R (load b A)

def Miss (P : Finset ℕ) (r : Flag → ℕ) (i n : ℕ) : Prop :=
  ∀ p ∈ P, n % p ≠ r (i,p)

variable {I P s : Finset ℕ} {i n : ℕ} {A B : Flags} {a : Family} {b β R x : ℝ}
  {r : Flag → ℕ}

lemma basis_miss (hm : Miss P r i n) (hs : s ⊆ P) :
    basis r (line i s) n = voltage s := by
  rw [basis,line_image,prod_image]
  · apply prod_congr rfl
    intro p hp
    exact ite_eq_right (hm p (hs hp))
  exact fun _ _ _ _ h => (Prod.mk.inj h).2

lemma project (hm : Miss P r i n) (hi : i ∉ I) (a : Family) (b R : ℝ) :
    amplitude (insert i I ×ˢ P) r (coeff (insert i I) a b R) n =
      amplitude (I ×ˢ P) r (projected I P a b R) n := by
  rw [amplitude,amplitude,sum_rows I P i hi,sum_comm]
  apply sum_congr rfl
  intro A hA
  have ha := mem_powerset.mp hA
  rw [projected,multiplier,sum_filter,mul_sum,sum_mul]
  apply sum_congr rfl
  intro s hs
  have he : basis r (line i s ∪ A) n = voltage s * basis r A n := by
    rw [←basis_miss hm (mem_powerset.mp hs)]
    exact prod_union (flags_disjoint ha hi _)
  rw [he,coeff,load_split ha hi,coeff_split ha hi]
  split <;> ring

lemma projected_miss (hm : Miss P r i n) (hi : i ∈ I) (a : Family) (b R : ℝ) :
    squareWeight (I ×ˢ P) r (coeff I a b R) n =
      squareWeight (I.erase i ×ˢ P) r (projected (I.erase i) P a b R) n := by
  unfold squareWeight
  rw [←project hm (notMem_erase i I), insert_erase hi]

lemma multiplier_full (h : ∀ s ⊆ P, a s ≠ 0 → price b s ≤ R/2)
    (hx : x ≤ R/2) : multiplier P a b R x = gain P a := by
  rw [multiplier,sum_filter,gain]
  apply sum_congr rfl
  intro s hs
  split
  · rfl
  next hh =>
    have hz : a s = 0 := by
      by_contra hn; exact hh (by linarith [h s (mem_powerset.mp hs) hn])
    simp [hz]

lemma multiplier_positive (hp : Primes P) (ha : ∀ s ⊆ P, 0 ≤ a s) (b R x : ℝ) :
    0 ≤ multiplier P a b R x ∧ multiplier P a b R x ≤ gain P a := by
  have hn : ∀ s ∈ P.powerset, 0 ≤ a s * voltage s := fun _ hs =>
    mul_nonneg (ha _ (mem_powerset.mp hs)) (voltage_pos (hp.sub (mem_powerset.mp hs))).le
  exact ⟨sum_nonneg (fun _ hs => hn _ (mem_filter.mp hs).1),
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun s h _ => hn s h⟩

lemma multiplier_delete (hb : 0 ≤ b) (hp : Primes P) (hc : gain P a = 0) (ha : a ∅ = 1)
    (hs : ∀ s ⊆ P, s ≠ ∅ → a s ≤ 0) (R x : ℝ) :
    0 ≤ multiplier P a b R x ∧ multiplier P a b R x ≤ 1 := by
  have hn : ∀ s ∈ P.powerset, s ≠ ∅ → a s * voltage s ≤ 0 :=
    fun s h hne => mul_nonpos_of_nonpos_of_nonneg (hs s (mem_powerset.mp h) hne)
      (voltage_pos (hp.sub (mem_powerset.mp h))).le
  unfold multiplier
  rw [sum_filter]
  constructor
  · by_cases h : x ≤ R
    · conv_lhs => rw [← hc]
      apply sum_le_sum
      intro s hm
      split
      · exact le_rfl
      next h' =>
        exact hn s hm (by rintro rfl; simp [price,cost,h] at h')
    have h₁ : ∀ s ∈ P.powerset, a s ≠ 0 → 0 ≤ price b s := by
      intro s _ _
      exact price_nn hb s
    exact sum_nonneg fun s hmem => by
      by_cases hz : a s = 0
      · simp [hz]
      rw [ite_eq_right (by linarith [h₁ s hmem hz] : ¬price b s + x ≤ R)]
  · have he : ∅ ∈ P.powerset := mem_powerset.mpr (empty_subset _)
    calc
      _ ≤ ∑ s ∈ P.powerset, if s = ∅ then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro s hm
        by_cases hh : s = ∅
        · subst s; split <;> simp [ha,voltage]
        rw [ite_eq_right hh]
        split
        · exact hn _ hm hh
        exact le_rfl
      _ = _ := by simp

lemma projected_energy {A : Flags} (I P : Finset ℕ) (a : Family) (b R : ℝ) :
    projected I P a b R A ^ 2 * (∏ u ∈ A, variance u) =
      diagonal I a A * multiplier P a b R (load b A) ^ 2 := by
  unfold projected diagonal; ring

theorem prime_energy (I : Finset ℕ) (hp : Primes P) (hr : 0 < R) (hb : 0 ≤ b)
    (hm : 0 < mass P a) (hc : I.card * budget P a (price b) ≤ R/4 * mass P a)
    (hs : ∀ s ⊆ P, a s ≠ 0 → price b s ≤ R/2) :
    mass P a ^ I.card / 2 * gain P a ^ 2 ≤ energy (I ×ˢ P) variance (projected I P a b R) := by
  apply (mul_le_mul_of_nonneg_right (good_tail I hp hb hr hm hc) (sq_nonneg (gain P a))).trans
  rw [sum_mul,sum_filter,energy]
  apply sum_le_sum
  intro A hA
  rw [projected_energy]
  split
  · next hh => rw [multiplier_full hs hh]
  exact mul_nonneg (diag_nn hp (mem_powerset.mp hA) a) (sq_nonneg _)

theorem total_lower (I : Finset ℕ) (hp : Primes P) (hr : 0 < R) (hb : 0 ≤ b)
    (hm : 0 < mass P a) (hc : I.card * budget P a (price b) ≤ R/4 * mass P a) :
    mass P a ^ I.card / 2 ≤ energy (I ×ˢ P) variance (coeff I a b R) := by
  rw [energy_cut]
  apply (good_tail I hp hb hr hm hc).trans
  apply sum_le_sum_of_subset_of_nonneg ?_
  · exact fun _ hi _ => diag_nn hp (mem_powerset.mp (mem_filter.mp hi).1) a
  intro A ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans (by linarith)⟩

end
end Goldbach.Weights
