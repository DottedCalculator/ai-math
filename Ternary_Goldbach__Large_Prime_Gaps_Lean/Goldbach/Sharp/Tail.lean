import Goldbach.Sharp.DivisorSum
import Goldbach.Sharp.Scales
import Goldbach.Weights.Cap

/-! # A second moment bound for the row weight

The surcharge bounds the contribution of unwanted shifts pointwise.
For the prescribed positions we sum an exponential moment of the number
of prime factors, which avoids a worst-case divisor estimate.
-/
namespace Goldbach.Sharp
open Real Finset Filter Weights
noncomputable section

variable {p k n : ℕ} {x R b : ℝ} {P I J : Finset ℕ} {r : Flag → ℕ} {a : Family}

theorem negative (h : Cutoff p x) (H : Profile P k a b R)
    (ht : Hits P J r n x) (hlog : ∀ q ∈ P, log x/2 ≤ log q)
    (hv : ∑ q ∈ P, v q ≤ 8*x/log x)
    (hj : (J.card:ℝ) ≤ x) (hb : log x ^ (p+2) ≤ b) (hr : R ≤ x) :
    |amplitude (J ×ˢ P) r (coeff J a b R) n| ≤ exp (3*step p x) := by
  have hl := h.logs_pos
  have hx := h.pos
  have hpay : log x ^ (p+1) ≤ b :=
    (pow_le_pow_right₀ (by linarith [h.logs]) (by omega : p+1 ≤ p+2)).trans hb
  have hs : ∀ A ⊆ J ×ˢ P, load b A ≤ R → (2 * log x) * A.card ≤ 2*step p x := by
    intro A _ he
    rw [load] at he
    rw [step,←mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [pow_succ] at hpay
    linarith only [he,hr,cost_nonneg A,mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg A.card)]
  apply (amplitude_bound H r n J (2*log x) _ (by positivity) hs).trans
  rw [exp_le_exp,exp_neg,two_mul (log x),exp_add,exp_log hx]
  have he : (x*x)⁻¹ * (∑ i ∈ J ×ˢ P, siteSize r n i) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    apply (ht.basis_sum H.primes hlog hl hv).trans
    have hu : 10*x/log x ≤ x := by
      rw [div_le_iff₀ hl]
      nlinarith [h.logs]
    exact mul_le_mul hj hu (by positivity) hx.le
  linarith [h.big]

lemma max_site (hp : Primes P) (hv : ∑ q ∈ P, v q ≤ 4*log x)
    (hm : I.Nonempty) (m : ℕ → ℕ)
    (ht : ∀ i ∈ I, ∀ q ∈ P, n%q = r (i,q) → q ∣ m i) :
    ∃ j ∈ I, ∑ u ∈ I ×ˢ P, siteSize r n u ≤ I.card * (4*log x + (hits P (m j):ℝ)) := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image I (fun i => hits P (m i)) hm
  refine ⟨j,hj,?_⟩
  rw [sum_product,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  have he : (∑ q ∈ P, siteSize r n (i,q)) ≤
      (∑ q ∈ P, v q) + ∑ q ∈ P, if n%q = r (i,q) then (1:ℝ) else 0 := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have hh := v_pos (hp _ hq)
    simp only [siteSize,psi]
    split <;> simp [abs_of_pos hh,hh.le]
  rw [sum_boole] at he
  apply he.trans
  apply add_le_add hv
  apply Nat.cast_le.mpr
  apply le_trans _ (hmax i hi)
  apply card_le_card
  intro q hq
  obtain ⟨hp,h⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hp,ht _ hi q hp h⟩

structure TunedPrice (D : Design) (p : ℕ) : Prop where
  cutoff : Cutoff p D.x
  price : log D.x^(p+2) ≤ D.b
  sum : (∑ q ∈ D.P, v q) ≤ 4*log D.x
  room : (16*D.k + 4*exp (4*D.k) : ℝ)*log D.x ≤ step p D.x
  height : D.R ≤ D.x
  large : ∀ q ∈ D.P, log D.x/2 ≤ log q
  harmonic : ∑ q ∈ D.P, v q ≤ 8*D.x/log D.x

namespace TunedPrice
variable {D : Design} (h : TunedPrice D p)
include h

lemma square (hd : Disjoint I J) (hi : I.card = D.k) (hj : J.card ≤ D.h)
    (hm : I.Nonempty) (m : ℕ → ℕ) (ht : ∀ i ∈ I, ∀ q ∈ D.P, n%q = r (i,q) → q ∣ m i)
    (hc : Hits D.B J r n D.x) :
    D.weight I J r n ^ 2 ≤ exp (13*step p D.x) * ∑ i ∈ I, score D.P D.k (m i) := by
  have hl := h.cutoff.logs_pos
  have hv := h.cutoff.positive
  have hl' : 16*(D.k:ℝ)*log D.x ≤ step p D.x := by
    linarith only [h.room,show 0 ≤ exp (4*D.k) * log D.x by positivity]
  obtain ⟨j,hj',hs⟩ := max_site D.env.primes h.sum hm m ht
  rw [hi] at hs
  have h₁ := amplitude_bound D.good.toProfile r n I 0 0 le_rfl (by simp)
  rw [neg_zero,exp_zero,one_mul,zero_add] at h₁
  have h₂ := negative h.cutoff D.bad.toProfile hc
    (fun _ hm => h.large _ (D.env.sub hm))
    ((sum_le_sum_of_subset_of_nonneg D.env.sub
      (fun _ hm _ => (v_pos (D.env.primes _ hm)).le)).trans h.harmonic)
    ((Nat.cast_le.mpr hj).trans D.few) h.price h.height
  have h₃ := (h₁.trans (exp_le_exp.mpr hs))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun i => score D.P D.k (m i)) (fun i _ => (exp_pos _).le) hj')
    (exp_pos _).le)
  rw [Design.weight,Design.main,Design.FlagsAt,square_join (grid_sep hd _),
    squareWeight,squareWeight,mul_pow,←pow_mul,←pow_mul]
  have sq4 (x : ℝ) : x^4 = |x|^4 := by rw [show 4 = 2*2 by decide,pow_mul,pow_mul,sq_abs]
  rw [show (2:ℕ)*2 = 4 by decide]
  conv_lhs => lhs; rw [sq4]
  conv_lhs => rhs; rw [sq4]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₃ 4)
    (pow_le_pow_left₀ (abs_nonneg _) h₂ 4) (by positivity) (by positivity)).trans
  rw [score,←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
  push_cast
  linarith only [hl']

lemma score_cost : exp (4*D.k) * (∑ q ∈ D.P, v q) ≤ step p D.x := by
  have hl := h.cutoff.logs_pos
  linarith only [mul_le_mul_of_nonneg_left h.sum (exp_pos (4*D.k)).le,h.room,
    show 0 ≤ (D.k:ℝ)*log D.x by positivity]

end TunedPrice
end
end Goldbach.Sharp
