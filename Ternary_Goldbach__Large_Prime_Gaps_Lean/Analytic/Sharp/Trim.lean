import Analytic.Sharp.Moment
import Analytic.Triple.Family

/-! # Removing large atoms before applying the three-row estimate -/
namespace Goldbach.Sharp
open Real Finset Weights Triple
noncomputable section

structure Trim (D : Design) (X V Z δ U : ℝ) (v p : ℕ) : Prop where
  room : Room D X Z V v δ U
  price : TunedPrice D p
  grid : X ≤ ((32*v:ℕ):ℝ)*exp (12*Sharp.step p D.x)
  negligible : U*exp (-70*Sharp.step p D.x) ≤ threshold D.k / 2

variable {D : Design} {X Z V δ U R : ℝ} {p d A v x : ℕ} {S T B : Finset ℕ}
  {σ : Side} {L : Line}

def clipped (p : ℕ) (W : Choice D X Z V d A v S T σ L) (R : ℝ) (e : Edge) : Signal :=
  fun n => if W.wt n ≤ trimLevel p D.x then W.signal R e n else 0

variable (W : Choice D X Z V d A v S T σ L) (e : Edge)

lemma clipped_le (n : ℕ) :
    0 ≤ clipped p W R e n ∧ clipped p W R e n ≤ W.signal R e n := by
  have hn := (W.dominated R e n).1
  unfold clipped
  split
  · exact ⟨hn,le_rfl⟩
  exact ⟨le_rfl,hn⟩

lemma clipped_cap (p : ℕ) (R : ℝ) (n : ℕ) :
    clipped p W R e n ≤ trimLevel p D.x / ((32*v:ℕ):ℝ) := by
  have hv := W.dom.pos
  have hp := W.volume_pos
  have ht : 0 < trimLevel p D.x := exp_pos _
  unfold clipped
  split
  · next hh =>
    apply (W.dominated R e n).2.trans
    rw [Choice.μ,Triple.slice]
    split
    · apply (div_le_div_of_nonneg_right hh (by positivity)).trans
      exact div_le_div_of_nonneg_left ht.le (by positivity) (le_mul_of_one_le_right
        (by positivity) W.volume_ge)
    positivity
  positivity

lemma total_discard (h : Trim D X V Z δ U v p) (R : ℝ) :
    ∑ n ∈ Ioc 0 (8*v), (W.signal R e n - clipped p W R e n) ≤
      exp (-70*Sharp.step p D.x) := by
  let m := 32*v
  have hm : 0 < m := Nat.mul_pos (by norm_num) W.dom.pos
  have hv := W.volume_pos
  have ht : 0 < trimLevel p D.x := exp_pos _
  have he := weighted_tail W h.price h.grid
  calc
    _ ≤ ∑ n ∈ Ioc 0 (8*v), (W.wt n^2 / trimLevel p D.x)/((m:ℝ)*W.volume) := by
      apply sum_le_sum
      intro n hn
      unfold clipped
      split
      · rw [sub_self]; positivity
      next hh =>
        rw [sub_zero]
        apply (W.dominated R e n).2.trans
        rw [Choice.μ,Triple.slice,ite_eq_left hn]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [le_div_iff₀ ht,sq]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge hh) (W.wt_nonneg _)
    _ ≤ ((m:ℝ)*exp (-70*Sharp.step p D.x)) / ((m:ℝ)*W.volume) := by
      rw [←sum_div]
      exact div_le_div_of_nonneg_right he (by positivity)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),mul_comm (exp _)]
      rw [mul_right_comm]
      exact le_mul_of_one_le_right (by positivity) W.volume_ge

lemma smoothed_discard (h : Trim D X V Z δ U v p) (R : ℝ)
    (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    (hx : x ∈ Icc (2*v) (6*v)) :
    ((32*v:ℕ):ℝ)*smooth (32*v) B (W.signal R e) x -
    ((32*v:ℕ):ℝ)*smooth (32*v) B (clipped p W R e) x ≤ threshold D.k / 2 := by
  have he := smooth_bound hB hb hx (f:=fun n => W.signal R e n-clipped p W R e n)
    (fun n => sub_nonneg.mpr (clipped_le W e n).2)
  have hi : smooth (32*v) B (fun n => W.signal R e n-clipped p W R e n) x =
      smooth (32*v) B (W.signal R e) x - smooth (32*v) B (clipped p W R e) x := by
    simp only [smooth,sum_sub_distrib,sub_div]
  rw [hi] at he
  rw [←mul_sub]
  apply (mul_le_mul_of_nonneg_left
    (he.trans (div_le_div_of_nonneg_right (total_discard W e h R) (by positivity)))
    (by positivity : (0:ℝ) ≤ (32*v:ℕ))).trans
  rw [←mul_div_assoc,mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right hcost (exp_pos _).le).trans h.negligible

lemma clip_mark (h : Trim D X V Z δ U v p) (hd : Strings.Apart S R) (hr : R < A)
    (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    (hx : x ∈ Icc (2*v) (6*v)) :
    ∃ e ∈ edges T, threshold (2*D.k) ≤
      ((32*v:ℕ):ℝ) * smooth (32*v) B (clipped p W R e) x := by
  obtain ⟨e,he,hh⟩ := W.mark h.room hd hr hB hb hcost hx
  have ht := smoothed_discard W e h R hB hb hcost hx
  have hk : 0 < (D.k:ℝ) := by
    exact_mod_cast (show 0 < D.k by have := W.setup.kpos; omega)
  refine ⟨e,he,le_trans ?_ (by linarith only [hh,ht] :
    threshold D.k /2 ≤ ((32*v:ℕ):ℝ)*smooth (32*v) B (clipped p W R e) x)⟩
  rw [threshold,threshold,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  norm_num

end
end Goldbach.Sharp
