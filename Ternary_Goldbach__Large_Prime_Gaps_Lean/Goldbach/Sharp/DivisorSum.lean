import Goldbach.Weights.Euler
import Goldbach.Strings.Bans

/-! # Exponential moments of the number of distinct sieving divisors -/
namespace Goldbach.Sharp
open Finset Weights Real
noncomputable section

def hits (P : Finset ℕ) (m : ℕ) := (P.filter (· ∣ m)).card
def score (P : Finset ℕ) (k m : ℕ) := exp (4*k*(hits P m:ℝ))

variable {P S : Finset ℕ} {k m : ℕ} {X : ℝ}

lemma score_product (hp : Primes P) (k m : ℕ) :
    score P k m ≤ ∑ S ∈ P.powerset, if period S ∣ m then ∏ _p ∈ S, exp (4*k) else 0 := by
  let f := fun p : ℕ => if p ∣ m then exp (4*k) else 0
  have he : score P k m = ∏ p ∈ P, if p ∣ m then exp (4*k) else 1 := by
    rw [←prod_filter,prod_const,←exp_nat_mul,score,hits,mul_comm]
  rw [he]
  apply le_trans (b:=∏ p ∈ P, (1+f p))
  · apply prod_le_prod₀
    · intro i _
      split <;> positivity
    intro p _
    unfold f
    split <;> simp
  rw [prod_one_add]
  apply sum_le_sum
  intro S hs
  by_cases h : period S ∣ m
  · rw [ite_eq_left h]
    exact le_of_eq (prod_congr rfl fun p hp => ite_eq_left ((dvd_per hp).trans h))
  have he : ∃ p ∈ S, ¬p ∣ m := by
    by_contra! hh
    have hsub : S ⊆ m.primeFactors := fun p h₀ => Nat.mem_primeFactors.mpr
      ⟨hp _ (mem_powerset.mp hs h₀),hh _ h₀,fun hm => h (hm ▸ dvd_zero _)⟩
    exact h ((per_dvd hsub).trans (Nat.prod_primeFactors_dvd m))
  obtain ⟨p,hp',hn⟩ := he
  rw [ite_eq_right h,prod_eq_zero hp' (show f p = 0 from ite_eq_right hn)]

lemma score_sum (hp : Primes P) (k : ℕ) (hx : 0 ≤ X) :
    (∑ m ∈ Icc 1 ⌊X⌋₊, score P k m) ≤ X * exp (exp (4*k) * ∑ p ∈ P, v p) := by
  apply (sum_le_sum (fun m _ => score_product hp k m)).trans
  rw [sum_comm,mul_sum]
  let f := fun p => exp (4*k) * v p
  have hn : ∀ p ∈ P, 0 ≤ f p := fun p hm => mul_nonneg (exp_pos _).le (v_pos (hp _ hm)).le
  have he : (∑ p ∈ P, exp (4*k)*v p) = ∑ p ∈ P, f p := rfl
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod_bound hn) hx)
  rw [prod_one_add,mul_sum]
  apply sum_le_sum
  intro S hs
  have hp' := hp.sub (mem_powerset.mp hs)
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  calc
    _ ≤ (X/(period S:ℝ)) * ∏ _p ∈ S, exp (4*k) := by
      have hh := (Strings.mult_count hp'.pos ⌊X⌋₊).trans
        (div_le_div_of_nonneg_right (Nat.floor_le hx) (Nat.cast_nonneg _))
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    _ = X * ∏ p ∈ S, (exp (4*k) / p) := by
      rw [prod_div_distrib,←Nat.cast_prod]
      unfold period
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hx
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hm
      have hpr := hp' _ hm
      have hp1 : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
      rw [show f p = _ from rfl,←mul_one_div]
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (show 0 < (p:ℝ)-1 by linarith) (by linarith)) (exp_pos _).le

lemma score_image (hp : Primes P) (k : ℕ) (hx : 0 ≤ X)
    {T : Finset ℕ} (f : ℕ → ℕ) (hf : Function.Injective f)
    (h : ∀ t ∈ T, 0 < f t ∧ (f t:ℝ) ≤ X) :
    (∑ t ∈ T, score P k (f t)) ≤ X * exp (exp (4*k) * ∑ p ∈ P, v p) := by
  rw [←sum_image hf.injOn]
  apply le_trans _ (score_sum hp k hx)
  apply sum_le_sum_of_subset_of_nonneg _ (fun m _ _ => (exp_pos _).le)
  intro m hm
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  exact mem_Icc.mpr ⟨(h t ht).1,Nat.le_floor (h t ht).2⟩

end
end Goldbach.Sharp
