import Goldbach.Weights.Profiles
import Mathlib.NumberTheory.Primorial

/-! # Harmonic sums on sets of squarefree divisors -/
namespace Goldbach.Weights
open Real Finset
noncomputable section

def euler (P : Finset ℕ) := ∏ p ∈ P, (1+v p)
def primeSlice (u m : ℕ) := m.primesLE \ u.primesLE

variable {P S : Finset ℕ} {u m p : ℕ} {t b : ℝ}

lemma primes_le (u : ℕ) : Primes u.primesLE := fun _ h => (Nat.mem_primesLE.mp h).2

lemma slice_primes (u m : ℕ) : Primes (primeSlice u m) :=
  (primes_le _).sub sdiff_subset

lemma mem_primeSlice : p ∈ primeSlice u m ↔ p.Prime ∧ u < p ∧ p ≤ m := by
  simp only [primeSlice,mem_sdiff,Nat.mem_primesLE]; grind

lemma euler_pos (h : Primes P) : 0 < euler P :=
  prod_pos fun _ hp => add_pos zero_lt_one (v_pos (h _ hp))

lemma euler_mono (hp : Primes P) (hs : S ⊆ P) : euler S ≤ euler P :=
  prod_le_prod_of_subset_of_one_le₀ hs
    (fun _ h => (add_pos zero_lt_one (v_pos (hp _ (hs h)))).le)
    (fun _ h _ => le_add_of_nonneg_right (v_pos (hp _ h)).le)

lemma euler_split (h : u ≤ m) : euler (primeSlice u m) * euler u.primesLE = euler m.primesLE := by
  apply prod_sdiff
  intro p hp
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨h₁.trans h,h₂⟩

lemma voltage_total (P : Finset ℕ) : ∑ s ∈ P.powerset, voltage s = euler P :=
  (prod_one_add _).symm

lemma v_identity (hp : p.Prime) : 1+v p = (1-(p:ℝ)⁻¹)⁻¹ := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h' : 0 < (p:ℝ)-1 := by linarith
  unfold v
  have h0 : 0 < (p:ℝ) := by linarith
  have h2 : 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p := by field_simp
  rw [h2,inv_div]; field_simp; ring
  
lemma euler_totient {Q : ℕ} (h : 0 < Q) :
    euler Q.primeFactors = (Q:ℝ) / Q.totient := by
  have hx : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr h
  have hf : euler Q.primeFactors =
      ∏ p ∈ Q.primeFactors, ((p:ℝ) / (↑(p-1:ℕ):ℝ)) := by
    apply prod_congr rfl
    intro i hi
    have hp := Nat.prime_of_mem_primeFactors hi
    have h₁ : 1 < (i:ℝ) := by exact_mod_cast hp.one_lt
    have hn : 0 < (i:ℝ)-1 := by linarith
    rw [v,Nat.cast_sub hp.one_le,Nat.cast_one]
    field_simp; ring
  have hn : 0 < ((∏ p ∈ Q.primeFactors, (p-1):ℕ):ℝ) := by
    exact_mod_cast (prod_pos fun p hp => Nat.sub_pos_of_lt
      (Nat.prime_of_mem_primeFactors hp).one_lt : 0 < ∏ p ∈ Q.primeFactors, (p-1))
  rw [hf,prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,div_eq_div_iff hn.ne' hx.ne',mul_comm]
  exact_mod_cast Nat.totient_mul_prod_primeFactors Q

lemma sum_v_log_euler (hp : Primes P) : ∑ p ∈ P, v p ≤ 2 * log (euler P) := by
  rw [euler,log_prod (fun p h => (add_pos zero_lt_one (v_pos (hp p h))).ne'),mul_sum]
  apply sum_le_sum
  intro p h
  have hpr := hp p h
  have hl : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
  have ht : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hl)
  rw [v_identity hpr,log_inv]
  have hv := v_le hpr
  rw [div_eq_mul_inv] at hv
  linarith [log_le_sub_one_of_pos ht]

/-- Cost of an additive statistic under the product law. -/
theorem charge (hp : Primes P) (f : ℕ → ℝ) (hn : ∀ p ∈ P, 0 ≤ f p) :
    ∑ s ∈ P.powerset, voltage s * (∑ p ∈ s, f p) ≤
      (∑ p ∈ P, f p * v p) * euler P := by
  calc
    _ = ∑ s ∈ P.powerset, ∑ p ∈ P, f p * (if p ∈ s then voltage s else 0) := by
      apply sum_congr rfl
      intro s hs
      rw [mul_comm,sum_mul]
      simp only [mul_ite,mul_zero,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hs)]
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro p hh
      rw [←mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (charge_one P v p hh
        (fun _ hm => (v_pos (hp _ hm)).le)) (hn _ hh)

theorem lower_mass (hp : Primes P) (hs : S ⊆ P) (ht : 0 < t)
    (hlog : (∑ p ∈ S, log p * v p) ≤ t/2) :
    euler S / 2 ≤ harmonicMass P t := by
  have hm := hp.sub hs
  have h := (charge hm (fun p => log p) (fun _ _ => log_natCast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hlog (euler_pos hm).le)
  have htail : (∑ s ∈ S.powerset with ¬cost s ≤ t, voltage s) * t ≤ (t/2)*euler S := by
    apply le_trans _ h
    rw [sum_mul,sum_filter]
    apply sum_le_sum
    intro s hv
    have hv' := (voltage_pos (hm.sub (mem_powerset.mp hv))).le
    split
    · next h' => exact mul_le_mul_of_nonneg_left (le_of_not_ge h') hv'
    exact mul_nonneg hv' (sum_nonneg fun _ _ => log_natCast_nonneg _)
  have he := sum_filter_add_sum_filter_not S.powerset (fun s => cost s ≤ t) voltage
  rw [voltage_total] at he
  apply le_trans (b:=harmonicMass S t)
  · apply le_of_mul_le_mul_right _ ht
    unfold harmonicMass levelSet
    linarith only [congrArg (fun x => x*t) he,htail]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powerset_mono.mpr hs))
    (fun _ h _ => (voltage_pos (hp.sub (mem_powerset.mp (mem_filter.mp h).1))).le)

lemma level_subset (hp : Primes P) (h : ∀ p ∈ P, u < p) (t : ℝ) :
    levelSet P t ⊆ (primeSlice u ⌊exp t⌋₊).powerset := by
  intro s hs
  obtain ⟨hmem,hcost⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hmem
  apply mem_powerset.mpr
  intro p hps
  have hl : log p ≤ cost s :=
    single_le_sum (f:=fun q : ℕ => log q) (fun _ _ => log_natCast_nonneg _) hps
  have hpr := hp _ (hsub hps)
  exact mem_primeSlice.mpr ⟨hpr,h p (hsub hps),Nat.le_floor
    ((log_le_iff_le_exp (by exact_mod_cast hpr.pos : (0:ℝ) < p)).mp (hl.trans hcost))⟩

lemma upper_mass (hp : Primes P) (h : ∀ p ∈ P, u < p) (t : ℝ) :
    harmonicMass P t ≤ euler (primeSlice u ⌊exp t⌋₊) := by
  rw [← voltage_total]
  exact sum_le_sum_of_subset_of_nonneg (level_subset hp h t) (fun s hs _ =>
    (voltage_pos ((slice_primes _ _).sub (mem_powerset.mp hs))).le)

lemma upper_price (hp : Primes P) (h : ∀ p ∈ P, u < p) (t : ℝ) (ht0 : 0 ≤ t) (hb : 0 ≤ b) :
    harmonicPrice P b t ≤
      (t + b * ∑ p ∈ primeSlice u ⌊exp t⌋₊, v p) * euler (primeSlice u ⌊exp t⌋₊) := by
  let S := primeSlice u ⌊exp t⌋₊
  have hs := slice_primes u ⌊exp t⌋₊
  have ht : (∑ s ∈ levelSet P t, voltage s * s.card) ≤ (∑ p ∈ S, v p) * euler S := by
    apply le_trans (b:=∑ s ∈ S.powerset, voltage s * s.card)
    · exact sum_le_sum_of_subset_of_nonneg (level_subset hp h t) (fun s hm _ =>
        mul_nonneg (voltage_pos (hs.sub (mem_powerset.mp hm))).le (by positivity))
    simpa using charge hs (fun _ => 1) (by simp)
  rw [add_mul]
  apply le_trans (b:= t * harmonicMass P t + b * ∑ s ∈ levelSet P t, voltage s * s.card)
  · rw [harmonicMass,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro s hm
    have h1 := (mem_filter.mp hm).2
    have h2 := (voltage_pos (hp.sub (mem_powerset.mp (mem_filter.mp hm).1))).le
    rw [price]
    linarith only [mul_le_mul_of_nonneg_right h1 h2]
  rw [mul_assoc b]
  exact add_le_add (mul_le_mul_of_nonneg_left (upper_mass hp h t) (by linarith))
    (mul_le_mul_of_nonneg_left ht hb)

end
end Goldbach.Weights
