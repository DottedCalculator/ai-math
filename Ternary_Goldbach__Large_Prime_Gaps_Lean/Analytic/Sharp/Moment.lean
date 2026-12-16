import Goldbach.Sharp.Tail
import Analytic.Triple.Window

/-! # Summing the second moment over starts -/
namespace Goldbach.Sharp
open Finset Real Weights Triple
noncomputable section

variable {D : Design} {X Z V : ℝ} {p v d A i : ℕ} {S T : Finset ℕ}
  {σ : Side} {L : Line}

def trimLevel (p : ℕ) (x : ℝ) := exp (100 * Sharp.step p x)

lemma at_site (W : Choice D X Z V d A v S T σ L) {n : ℕ} (hn : n ∈ Ioc 0 (8*v))
    (hi : i ∈ W.I ∨ i ∈ W.J) :
    0 < (W.coordinate i).val n ∧ ((W.coordinate i).val n:ℝ) ≤ X := by
  rw [Choice.coordinate,atIndex_site W.start_ok]
  obtain ⟨hl,hu⟩ := W.site_size (mem_Ioc.mp hn).2 hi
  exact ⟨Nat.cast_pos.mp ((by linarith [W.setup.X_pos] : 0 < X/5).trans_le hl),hu⟩

lemma second_moment (W : Choice D X Z V d A v S T σ L) (H : TunedPrice D p) :
    (∑ n ∈ Ioc 0 (8*v), W.wt n ^ 2) ≤ X * exp (15 * Sharp.step p D.x) := by
  let τ := Sharp.step p D.x
  have hx := W.setup.X_pos
  have hv : 0 < τ := H.cutoff.positive
  have hs := W.setup.kpos
  have hne : W.I.Nonempty := card_pos.mp (by rw [W.card]; omega)
  have term (n : ℕ) (hn : n ∈ Ioc 0 (8*v)) :
      W.wt n^2 ≤ exp (13*τ) * ∑ i ∈ W.I, score D.P D.k ((W.coordinate i).val n) := by
    have ht : 2*A ≤ L.val n := W.start_ok.trans (Nat.le_add_right ..)
    apply H.square W.disj W.card W.small hne
    · intro i _ q hq he
      rw [Choice.coordinate,atIndex_site W.start_ok]
      exact (W.roots.divides (i:=i) (t:=n) hq (by omega)).mp he
    rw [W.setup.logX]
    apply W.roots.hits ht _ D.env.sub
    intro i hi
    have h := at_site W hn (Or.inr hi)
    rwa [Choice.coordinate,atIndex_site W.start_ok] at h
  have overall (i : ℕ) (hi : i ∈ W.I) :
      ∑ n ∈ Ioc 0 (8*v), score D.P D.k ((W.coordinate i).val n) ≤ X * exp τ :=
    (score_image D.env.primes D.k hx.le (W.coordinate i).val (W.coordinate i).mono.injective
        (fun _ h => at_site W h (Or.inl hi))).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr H.score_cost) hx.le)
  have hk : (D.k:ℝ) ≤ exp τ := W.setup.kle.trans
    ((log_le_iff_le_exp W.setup.x_pos).mp H.cutoff.upper)
  apply (sum_le_sum term).trans
  rw [←mul_sum,sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum overall) (exp_pos _).le).trans
  rw [sum_const,nsmul_eq_mul,W.card]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk
    (mul_pos hx (exp_pos _)).le) (exp_pos _).le).trans_eq
  change exp (13*τ) * (exp τ * (X * exp τ)) = X * exp (15*τ)
  rw [show 15*τ = 13*τ+τ+τ by ring,exp_add,exp_add]
  ring

lemma weighted_tail (W : Choice D X Z V d A v S T σ L) (H : TunedPrice D p)
    (hg : X ≤ ((32*v:ℕ):ℝ) * exp (12*Sharp.step p D.x)) :
    (∑ n ∈ Ioc 0 (8*v), W.wt n^2 / trimLevel p D.x) ≤
      (↑(32*v:ℕ):ℝ) * exp (-70 * Sharp.step p D.x) := by
  rw [←sum_div]
  apply (div_le_div_of_nonneg_right (second_moment W H) (exp_pos _).le).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg (exp_pos _).le)
    (exp_pos _).le).trans
  rw [mul_assoc,←exp_add,mul_div_assoc,←exp_sub]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [H.cutoff.positive])) (by positivity)

end
end Goldbach.Sharp
