import Goldbach.Weights.Grid

/-!
# Truncating the tensor product

A prime used by a deletion label pays a surcharge in addition to log p.
Thus one constraint bounds both the product and the number of active
flags. For the primality labels the surcharge is zero.
-/
namespace Goldbach.Weights
open Finset Real
noncomputable section

def price (b : ℝ) (s : Finset ℕ) := cost s + b*s.card
def load (b : ℝ) (A : Flags) := logCost A + b*A.card

def coeff (I : Finset ℕ) (a : Family) (b R : ℝ) (A : Flags) :=
  if load b A ≤ R then prodCoeff I a A else 0

def envelope (I : Finset ℕ) (a : Family) (A : Flags) := |prodCoeff I a A|

def diagonal (I : Finset ℕ) (a : Family) (A : Flags) :=
  prodCoeff I a A ^ 2 * ∏ u ∈ A, variance u

def tiltMass (P : Finset ℕ) (a : Family) (b β : ℝ) :=
  ∑ s ∈ P.powerset, a s ^ 2 * voltage s * exp (β * price b s)

lemma price_nn {b : ℝ} (hb : 0 ≤ b) (s : Finset ℕ) : 0 ≤ price b s :=
  add_nonneg (sum_nonneg fun _ _ => log_natCast_nonneg _) (by positivity)

lemma load_nn {b : ℝ} (hb : 0 ≤ b) (A : Flags) : 0 ≤ load b A :=
  add_nonneg (cost_nonneg _) (by positivity)

variable {I P s : Finset ℕ} {i : ℕ} {A B : Flags} {a : Family} {b β R : ℝ}

lemma load_split (h : A ⊆ I ×ˢ P) (hi : i ∉ I) (s : Finset ℕ) (b : ℝ) :
    load b (line i s ∪ A) = price b s + load b A := by
  have hd := flags_disjoint h hi s
  rw [load,subset_cost A s i hd,card_union_of_disjoint hd,line_card,price,load]
  push_cast; ring

lemma variance_nn (hp : Primes P) (h : A ⊆ I ×ˢ P) :
    0 ≤ ∏ u ∈ A, variance u := prod_nonneg fun _ hu =>
  (v_pos (hp _ (mem_product.mp (h hu)).2)).le

lemma diag_nn (hp : Primes P) (h : A ⊆ I ×ˢ P) (a : Family) :
    0 ≤ diagonal I a A := mul_nonneg (sq_nonneg _) (variance_nn hp h)

lemma diag_split (h : A ⊆ I ×ˢ P) (hi : i ∉ I) (s : Finset ℕ) (a : Family) :
    diagonal (insert i I) a (line i s ∪ A) = a s ^ 2 * voltage s * diagonal I a A := by
  rw [diagonal,diagonal,coeff_split h hi,voltage_split h hi]; ring

lemma diag_total (I P : Finset ℕ) (a : Family) :
    ∑ A ∈ (I ×ˢ P).powerset, diagonal I a A = mass P a ^ I.card := energy_grid I P a

lemma energy_envelope (I P : Finset ℕ) (a : Family) :
    energy (I ×ˢ P) variance (envelope I a) = mass P a ^ I.card := by
  simpa only [energy,envelope,sq_abs] using energy_grid I P a

lemma energy_cut (I P : Finset ℕ) (a : Family) (b R : ℝ) :
    energy (I ×ˢ P) variance (coeff I a b R) =
      ∑ A ∈ (I ×ˢ P).powerset with load b A ≤ R, diagonal I a A := by
  rw [energy,sum_filter]
  apply sum_congr rfl
  intro A _
  unfold coeff diagonal
  split <;> simp

lemma energy_cut_le (hp : Primes P) (I : Finset ℕ) (a : Family) (b R : ℝ) :
    energy (I ×ˢ P) variance (coeff I a b R) ≤ mass P a ^ I.card := by
  rw [energy_cut,←diag_total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ h _ => diag_nn hp (mem_powerset.mp h) a)

lemma coeff_dom (I P : Finset ℕ) (a : Family) (b R : ℝ) :
    Dominates (I ×ˢ P) (envelope I a) (coeff I a b R) := by
  intro A _
  unfold envelope coeff
  split
  · exact le_rfl
  rw [abs_zero]; exact abs_nonneg _

def Shrinks (P : Finset ℕ) (a : Family) : Prop :=
  ∀ s t, s ⊆ t → t ⊆ P → |a t| ≤ |a s|

lemma envelope_decreases (ha : Shrinks P a) (I : Finset ℕ) :
    Decreasing (I ×ˢ P) (envelope I a) := by
  intro A B hab hb
  rw [envelope,envelope,prodCoeff,prodCoeff,abs_prod,abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
    ha _ _ (pick_mono hab i) (pick_subset hb i)

theorem tilt_factor (I P : Finset ℕ) (a : Family) (b β : ℝ) :
    ∑ A ∈ (I ×ˢ P).powerset, diagonal I a A * exp (β * load b A) =
      tiltMass P a b β ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [diagonal,prodCoeff,load,logCost]
  | @insert i I hi ih =>
    rw [sum_rows _ _ _ hi,card_insert_of_notMem hi,pow_succ',←ih]
    conv_rhs => lhs; unfold tiltMass
    rw [sum_mul]
    apply sum_congr rfl
    intro s _
    rw [mul_sum]
    apply sum_congr rfl
    intro A ha
    rw [diag_split (mem_powerset.mp ha) hi, load_split (mem_powerset.mp ha) hi,
      mul_add,exp_add]
    ring

lemma first_moment (I P : Finset ℕ) (a : Family) (b : ℝ) :
    ∑ A ∈ (I ×ˢ P).powerset, diagonal I a A * load b A =
      I.card * budget P a (price b) * mass P a ^ (I.card-1) := by
  induction I using Finset.induction_on with
  | empty => simp [load,logCost]
  | @insert i I hi ih =>
    have he : (∑ A ∈ (insert i I ×ˢ P).powerset,
        diagonal (insert i I) a A * load b A) =
        budget P a (price b) * mass P a ^ I.card +
          mass P a * (∑ A ∈ (I ×ˢ P).powerset, diagonal I a A * load b A) := by
      rw [sum_rows _ _ _ hi,←diag_total,budget,mass,sum_mul,sum_mul,←sum_add_distrib]
      apply sum_congr rfl
      intro s _
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro A ha
      rw [diag_split (mem_powerset.mp ha) hi, load_split (mem_powerset.mp ha) hi]
      ring
    rw [he,ih,card_insert_of_notMem hi,Nat.add_sub_cancel]
    cases I.card with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one,pow_succ,Nat.cast_succ]; ring

theorem good_tail (I : Finset ℕ) (hp : Primes P) (hb : 0 ≤ b) (hr : 0 < R)
    (hm : 0 < mass P a) (hc : I.card * budget P a (price b) ≤ R / 4 * mass P a) :
    mass P a ^ I.card / 2 ≤
      ∑ A ∈ (I ×ˢ P).powerset with load b A ≤ R/2, diagonal I a A := by
  have hmn : I.card * budget P a (price b) * mass P a ^ (I.card-1) ≤ R/4 * mass P a ^ I.card := by
    by_cases hz : I.card = 0
    · simp [hz]; positivity
    apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ mass P a ^ (I.card-1))).trans_eq
    rw [mul_assoc, ← pow_succ',Nat.sub_add_cancel (by omega)]
  have he := (first_moment I P a b).trans_le hmn
  have ht := sum_filter_add_sum_filter_not (I ×ˢ P).powerset
    (fun A => load b A ≤ R/2) (diagonal I a)
  rw [diag_total] at ht
  have hu : (∑ A ∈ (I ×ˢ P).powerset with ¬load b A ≤ R/2, diagonal I a A) * (R/2) ≤
      ∑ A ∈ (I ×ˢ P).powerset, diagonal I a A * load b A := by
    rw [sum_mul,sum_filter]
    apply sum_le_sum
    intro A ha
    have hn := diag_nn hp (mem_powerset.mp ha) a
    split
    · next hh => exact mul_le_mul_of_nonneg_left (le_of_not_ge hh) hn
    exact mul_nonneg hn (load_nn hb A)
  apply le_of_mul_le_mul_right _ hr
  linarith only [hu,he,congrArg (fun x : ℝ => x*R) ht]

/-- For deletion weights, only a small tail can survive a projection. -/
theorem tilted_bound (hp : Primes P) (hb : 0 ≤ b) (hβ : 0 < β)
    (hm : 0 < mass P a)
    (hsmall : ∀ s ⊆ P, a s ≠ 0 → β * price b s ≤ 1) :
    tiltMass P a b β ≤ mass P a * exp (2 * β * budget P a (price b) / mass P a) := by
  have hstep : tiltMass P a b β ≤ mass P a + 2*β * budget P a (price b) := by
    unfold tiltMass mass budget
    rw [mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro s hs
    by_cases h : a s = 0
    · simp [h]
    have hu := hsmall s (mem_powerset.mp hs) h
    have hpos := mul_nonneg hβ.le (price_nn hb s)
    have he := abs_exp_sub_one_sub_id_le (x:=β*price b s) (by rwa [abs_of_nonneg hpos])
    have hlt : exp (β*price b s) ≤ 1+2*β*price b s := by
      nlinarith only [(abs_le.mp he).2,mul_le_mul_of_nonneg_right hu hpos]
    have hv := (voltage_pos (hp.sub (mem_powerset.mp hs))).le
    apply (mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ a s ^ 2 * voltage s)).trans_eq
    ring
  apply hstep.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hm.le)
  rw [mul_add,mul_div_cancel₀ _ hm.ne']
  exact (by ring_nf; exact le_rfl)

theorem bad_tail (I : Finset ℕ) (hp : Primes P) (hb : 0 ≤ b) (hβ : 0 < β)
    (hm : 0 < mass P a) (hsmall : ∀ s ⊆ P, a s ≠ 0 → β * price b s ≤ 1)
    (hc : I.card * budget P a (price b) ≤ R/8 * mass P a) :
    (∑ A ∈ (I ×ˢ P).powerset with ¬load b A ≤ R/2, diagonal I a A)
      ≤ mass P a ^ I.card * exp (-(β*R/4)) := by
  apply le_of_mul_le_mul_right _ (exp_pos (β*(R/2)))
  calc
    _ ≤ ∑ A ∈ (I ×ˢ P).powerset, diagonal I a A * exp (β * load b A) := by
      rw [sum_mul,sum_filter]
      apply sum_le_sum
      intro A ha
      have hn := diag_nn hp (mem_powerset.mp ha) a
      split
      · next hh =>
        exact mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hh) hβ.le)) hn
      exact mul_nonneg hn (exp_pos _).le
    _ ≤ (mass P a * exp (2 * β * budget P a (price b) / mass P a)) ^ I.card := by
      rw [tilt_factor]
      have hn : 0 ≤ tiltMass P a b β := sum_nonneg fun _ hs =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (voltage_pos (hp.sub (mem_powerset.mp hs))).le)
          (exp_pos _).le
      exact pow_le_pow_left₀ hn (tilted_bound hp hb hβ hm hsmall) _
    _ ≤ _ := by
      rw [mul_pow,←Real.exp_nat_mul,mul_assoc (mass P a ^ _),←exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp, ←mul_div_assoc, div_le_iff₀ hm]
      linarith only [mul_le_mul_of_nonneg_left hc hβ.le]

end
end Goldbach.Weights
