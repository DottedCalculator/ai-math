import Goldbach.Weights.Design

/-! # Pointwise bounds without any assumption of independent hits -/
namespace Goldbach.Weights
open Finset Real
noncomputable section

def siteSize (r : Flag → ℕ) (n : ℕ) (i : Flag) :=
  |psi (v i.2) (r i) (n%i.2)|

/-- The roots hit in a row divide a single positive integer of controlled size. -/
def Hits (P I : Finset ℕ) (r : Flag → ℕ) (n : ℕ) (x : ℝ) :=
  ∀ i ∈ I, ∃ m : ℕ, 0 < m ∧ log m ≤ x ∧ ∀ p ∈ P, n%p = r (i,p) → p ∣ m

variable {P I : Finset ℕ} {x u R b : ℝ} {n : ℕ} {r : Flag → ℕ} {a : Family}

lemma Hits.count (hp : Primes P) (hlog : ∀ p ∈ P, log x/2 ≤ log p)
    (h : Hits P I r n x) {i : ℕ} (hi : i ∈ I) (hl : 0 < log x) :
    ((P.filter (fun p => n%p = r (i,p))).card:ℝ) ≤ 2*x/log x := by
  obtain ⟨m,hm,hx,hd⟩ := h i hi
  let T := P.filter (fun p => n%p = r (i,p))
  have ht : T ⊆ m.primeFactors := by
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp p h,hd p h h',hm.ne'⟩
  have hu : period T ≤ m := Nat.le_of_dvd hm ((per_dvd ht).trans (Nat.prod_primeFactors_dvd m))
  have hpr := hp.sub (show T ⊆ P from filter_subset ..)
  have hn : 0 < (period T:ℝ) := by exact_mod_cast hpr.pos
  have h₁ := (log_le_log hn (Nat.cast_le.mpr hu)).trans hx
  have h₂ : (T.card:ℝ)*(log x/2) ≤ x := by
    rw [←nsmul_eq_mul,←sum_const]
    rw [period,Nat.cast_prod,Real.log_prod (fun _ h => by exact_mod_cast (hpr _ h).ne_zero)] at h₁
    exact (sum_le_sum (fun p h => hlog p (mem_filter.mp h).1)).trans h₁
  rw [le_div_iff₀ hl]
  change T.card * log x ≤ _
  linarith only [h₂]

lemma Hits.basis_sum (hp : Primes P) (hlog : ∀ p ∈ P, log x/2 ≤ log p)
    (h : Hits P I r n x) (hl : 0 < log x) (hv : ∑ p ∈ P, v p ≤ 8*x/log x) :
    ∑ a ∈ I ×ˢ P, siteSize r n a ≤ I.card * (10*x/log x) := by
  rw [sum_product,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  have he : (∑ p ∈ P, siteSize r n (i,p)) ≤
      (∑ p ∈ P, v p) + ∑ p ∈ P, if n%p = r (i,p) then (1:ℝ) else 0 := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro p hp'
    have hh := v_pos (hp _ hp')
    simp only [siteSize,psi]
    split <;> simp [abs_of_pos hh,hh.le]
  rw [sum_boole] at he
  have hc := h.count hp hlog hi hl
  simp only [div_eq_mul_inv] at hv hc ⊢
  linarith

theorem amplitude_bound {k : ℕ} (H : Profile P k a b R) (r : Flag → ℕ) (n : ℕ)
    (I : Finset ℕ) (s L : ℝ) (_h : 0 ≤ s) (hsize : ∀ A ⊆ I ×ˢ P,
      load b A ≤ R → s * A.card ≤ L) :
    |amplitude (I ×ˢ P) r (coeff I a b R) n| ≤
      exp (L + exp (-s) * ∑ i ∈ I ×ˢ P, siteSize r n i) := by
  let U := I ×ˢ P
  let z := fun i => exp (-s) * siteSize r n i
  have hz : ∀ i, 0 ≤ z i := fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)
  rw [amplitude,exp_add,mul_sum,exp_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ exp L * ∑ A ∈ U.powerset, ∏ i ∈ A, z i := by
      rw [mul_sum]
      apply sum_le_sum
      intro A ha
      have hs := mem_powerset.mp ha
      rw [abs_mul]
      by_cases hA : load b A ≤ R
      · have hn := (H.short I A hs).1
        apply (mul_le_of_le_one_left (abs_nonneg _) hn).trans
        unfold z siteSize
        rw [prod_mul_distrib,prod_const,←exp_nat_mul, ←mul_assoc,←exp_add]
        unfold basis
        rw [abs_prod]
        apply le_mul_of_one_le_left (prod_nonneg fun _ _ => abs_nonneg _)
        rw [one_le_exp_iff]
        linarith [hsize A hs hA]
      rw [coeff,ite_eq_right hA,abs_zero,zero_mul]
      exact mul_nonneg (exp_pos _).le (prod_nonneg (fun _ _ => hz _))
    _ ≤ _ := by
      rw [←prod_one_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (hz i))
        (fun i _ => by simpa only [add_comm] using add_one_le_exp (z i))

theorem good_amplitude {k : ℕ} (H : Positive P k a R)
    (h : Hits P I r n x) (hlog : ∀ p ∈ P, log x/2 ≤ log p)
    (hl : 0 < log x) (hv : ∑ p ∈ P, v p ≤ 8*x/log x) :
    |amplitude (I ×ˢ P) r (coeff I a 0 R) n| ≤ exp (I.card * (10*x/log x)) := by
  have hh := amplitude_bound H.toProfile r n I 0 0 le_rfl (by simp)
  simpa only [neg_zero,exp_zero,one_mul,zero_add] using hh.trans
    (exp_le_exp.mpr (by simpa using h.basis_sum H.primes hlog hl hv :
      0 + exp (-0) * ∑ i ∈ I ×ˢ P, siteSize r n i ≤ I.card * (10*x/log x)))

theorem bad_amplitude {k : ℕ} (H : Profile P k a b R)
    (h : Hits P I r n x) (hlog : ∀ p ∈ P, log x/2 ≤ log p)
    (hl : 10 ≤ log x) (hx : 1 ≤ x) (hv : ∑ p ∈ P, v p ≤ 8*x/log x)
    (hi : (I.card:ℝ) ≤ x) (hb : log x ^ 2 ≤ b) (hr : R ≤ x) :
    |amplitude (I ×ˢ P) r (coeff I a b R) n| ≤ exp (3*x/log x) := by
  have hl0 : 0 < log x := by linarith
  have hx0 : 0 < x := by linarith
  have hs : ∀ A ⊆ I ×ˢ P, load b A ≤ R → (2 * log x) * A.card ≤ 2*x/log x := by
    intro A _ hh
    rw [load] at hh
    rw [le_div_iff₀ hl0]
    linarith only [hh,hr,cost_nonneg A,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg A.card)]
  apply (amplitude_bound H r n I (2*log x) _ (by positivity) hs).trans
  rw [exp_le_exp,exp_neg,two_mul (log x),exp_add,exp_log hx0]
  have hh := h.basis_sum H.primes hlog hl0 hv
  have he : (x*x)⁻¹ * (∑ i ∈ I ×ˢ P, siteSize r n i) ≤ x/log x := by
    rw [inv_mul_le_iff₀ (by positivity)]
    apply hh.trans
    calc
      _ ≤ x * (10*x/log x) := by gcongr
      _ ≤ _ := by field_simp; linarith [log_le_self hx0.le]
  simp only [div_eq_mul_inv] at he ⊢
  linarith

def capLog (k : ℕ) (x : ℝ) := (20*k + 6) * x / log x

theorem Design.cap (D : Design) {J : Finset ℕ} (hd : Disjoint I J)
    (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (ha : Hits D.P I r n D.x) (hc : Hits D.B J r n D.x)
    (hlog : ∀ p ∈ D.P, log D.x/2 ≤ log p)
    (hl : 10 ≤ log D.x) (hv : ∑ p ∈ D.P, v p ≤ 8*D.x/log D.x)
    (hb : log D.x ^ 2 ≤ D.b) (hr : D.R ≤ D.x) :
    D.weight I J r n ≤ exp (capLog D.k D.x) := by
  have hbp := D.env.sub
  have h₁ := good_amplitude D.good ha hlog (by linarith) hv
  have h₂ := bad_amplitude D.bad.toProfile hc (fun p hp => hlog p (hbp hp))
    hl D.env.pos ((sum_le_sum_of_subset_of_nonneg hbp (fun p hp _ =>
      (v_pos (D.env.primes p hp)).le)).trans hv)
    ((Nat.cast_le.mpr hj).trans D.few) hb hr
  have hh : (I.card:ℝ) * (10*D.x/log D.x) ≤ (D.k:ℝ)*(10*D.x/log D.x) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      (by have hh := D.env.pos; have : 0 < log D.x := by linarith
          exact div_nonneg (by linarith) this.le)
  unfold weight FlagsAt main
  rw [square_join (grid_sep hd _),squareWeight,squareWeight]
  conv_lhs => lhs; rw [←sq_abs]
  conv_lhs => rhs; rw [←sq_abs]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (abs_nonneg _) h₂ 2) (sq_nonneg _) (sq_nonneg _)).trans
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,exp_le_exp,capLog]
  push_cast
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end
end Goldbach.Weights
