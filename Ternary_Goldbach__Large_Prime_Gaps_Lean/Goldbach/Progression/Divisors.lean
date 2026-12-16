import Goldbach.Progression.Linear
import Goldbach.Triple.Factorial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! # A truncated divisor sum for smooth values in a short progression -/
namespace Goldbach.Progression
open Finset Real Triple
noncomputable section
open Classical

variable {Y t m b : ℕ} {a : ℤ} {s x : ℝ} {S : Finset ℕ}

/-- Stop multiplying prime factors before the product leaves the interval. -/
lemma part (hy : 0 < Y) (ht : 1 ≤ (t:ℝ))
    (h : (Y:ℝ)/t ≤ m) (hs : SmoothAt t m) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Y ∧ d ∣ m ∧ (Y:ℝ)/t ≤ d := by
  let F := (Icc 1 Y).filter (· ∣ m)
  have hn : F.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hy⟩,one_dvd _⟩⟩
  let d := F.max' hn
  obtain ⟨hd,hdm⟩ := mem_filter.mp (show d ∈ F from max'_mem ..)
  obtain ⟨hp,hu⟩ := mem_Icc.mp hd
  refine ⟨d,hp,hu,hdm,?_⟩
  by_contra! he
  obtain ⟨q,hq⟩ := hdm
  have hq' : q ≠ 1 := by
    intro hq'
    simp [hq'] at hq
    exact he.not_ge (hq ▸ h)
  obtain ⟨p,hp',hdp⟩ := Nat.exists_prime_and_dvd hq'
  have hdp' : d*p ∣ m := hq.symm ▸ Nat.mul_dvd_mul_left d hdp
  have hp₀ := hs p hp' ((dvd_mul_left p d).trans hdp')
  have hlt : d*p ≤ Y := by
    have hle := (lt_div_iff₀ (show 0 < (t:ℝ) by linarith)).mp he
    exact (Nat.mul_le_mul_left d hp₀).trans (by exact_mod_cast hle.le)
  have hmem : d*p ∈ F := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hp'.pos,hlt⟩,hdp'⟩
  exact (lt_mul_of_one_lt_right hp hp'.one_lt).not_ge (le_max' _ _ hmem)

def increment (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => x^(n+1)-x^n

lemma inc_nonneg (hx : 1 ≤ x) (n : ℕ) : 0 ≤ increment x n := by
  cases n with
  | zero => exact zero_le_one
  | succ n => exact sub_nonneg.mpr (pow_le_pow_right₀ hx (Nat.le_succ _))

lemma telescope (x : ℝ) (n : ℕ) : (∑ i ∈ range (n+1), increment x i) = x^n := by
  induction n with
  | zero => simp [increment]
  | succ n ih => rw [sum_range_succ,ih,increment]; ring

lemma sum_inc (x : ℝ) {n : ℕ} (h : n < Y) :
    (∑ i : Fin Y, if i.val ≤ n then increment x i.val else 0) = x^n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ n then increment x i else 0),←sum_filter]
  have he : (range Y).filter (· ≤ n) = range (n+1) := by
    ext i
    simp only [mem_filter,mem_range]; omega
  rw [he,telescope]

lemma factorization (hm : 0 < m) (hs : SmoothAt t m) :
    (∏ p : ↥t.primesLE, p.val ^ m.factorization p.val) = m := by
  rw [←attach_eq_univ,prod_attach t.primesLE (fun p => p ^ m.factorization p)]
  have h : m.factorization.support ⊆ t.primesLE := by
    intro p hp
    have he := Finsupp.mem_support_iff.mp hp
    have h₁ : p.Prime := by_contra fun h => he (Nat.factorization_eq_zero_of_not_prime _ h)
    have h₂ : p ∣ m := by_contra fun h => he (Nat.factorization_eq_zero_of_not_dvd h)
    exact Nat.mem_primesLE.mpr ⟨hs _ h₁ h₂,h₁⟩
  exact (m.factorization.prod_of_support_subset h (fun p n => p^n)
    (fun _ _ => pow_zero _)).symm.trans (Nat.prod_factorization_pow_eq_self hm.ne')

abbrev Orders (t Y : ℕ) := ↥t.primesLE → Fin Y

def product (f : Orders t Y) := ∏ p, p.val^(f p).val

def mass (s : ℝ) (f : Orders t Y) :=
  ∏ p, increment ((p.val:ℝ)^s) (f p).val

def bounded (f : Orders t Y) (d : ℕ) := ∀ p, (f p).val ≤ d.factorization p.val

lemma product_dvd (hm : 0 < m) (hs : SmoothAt t m) {f : Orders t Y} (h : bounded f m) :
    product f ∣ m := by
  suffices h' : product f ∣ ∏ p : ↥t.primesLE, p.val^m.factorization p.val by
    rwa [factorization hm hs] at h'
  exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

lemma product_pos (f : Orders t Y) : 0 < product f :=
  prod_pos fun p _ => pow_pos (Nat.mem_primesLE.mp p.property).2.pos _

lemma mass_nonneg (hs : 0 ≤ s) (f : Orders t Y) : 0 ≤ mass s f :=
  prod_nonneg fun p _ => inc_nonneg (one_le_rpow
    (by exact_mod_cast (Nat.mem_primesLE.mp p.property).2.one_le) hs) _

lemma mass_sum (s : ℝ) (hm : 0 < m) (hy : m ≤ Y) (hs : SmoothAt t m) :
    (m:ℝ)^s = ∑ f : Orders t Y, if bounded f m then mass s f else 0 := by
  let W (p : ↥t.primesLE) (i : Fin Y) :=
    if i.val ≤ m.factorization p.val then increment ((p.val:ℝ)^s) i.val else 0
  have he (p : ↥t.primesLE) : ∑ i, W p i = ((p.val:ℝ)^m.factorization p.val)^s := by
    rw [←rpow_natCast_mul (Nat.cast_nonneg _),mul_comm,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact sum_inc _ ((Nat.factorization_lt _ hm.ne').trans_le hy)
  calc
    _ = ∏ p : ↥t.primesLE, ((p.val:ℝ)^m.factorization p.val)^s := by
      rw [finsetProd_rpow _ (fun p : ↥t.primesLE => (p.val:ℝ)^m.factorization p.val)
        (fun _ _ => by positivity)]
      simp only [←Nat.cast_pow,←Nat.cast_prod,factorization hm hs]
    _ = ∏ p : ↥t.primesLE, ∑ i, W p i := prod_congr rfl (fun _ _ => (he _).symm)
    _ = _ := by
      rw [Fintype.prod_sum W]
      apply sum_congr rfl
      intro f _
      by_cases h : bounded f m
      · rw [ite_eq_left h]
        exact prod_congr rfl fun i _ => ite_eq_left (h i)
      rw [ite_eq_right h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (show W i (f i) = 0 from ite_eq_right hi)

def mean (t Y : ℕ) (s : ℝ) :=
  ∏ p ∈ t.primesLE, ∑ i : Fin Y, increment ((p:ℝ)^s) i.val / (p:ℝ)^i.val

lemma mean_eq (t Y : ℕ) (s : ℝ) :
    mean t Y s = ∑ f : Orders t Y, mass s f / product f := by
  unfold mean
  rw [←prod_attach,attach_eq_univ,Fintype.prod_sum]
  apply sum_congr rfl
  intro f _
  simp only [mass,product,Nat.cast_prod,Nat.cast_pow,prod_div_distrib]

theorem smooth_moment (hs : 0 ≤ s) (hc : b.Coprime a.natAbs) (hS : S ⊆ range Y)
    (d : ℕ → ℕ) (h : ∀ j ∈ S, 0 < d j ∧ d j ≤ Y ∧ d j ∣ size a b j ∧ SmoothAt t (d j)) :
    (∑ j ∈ S, (d j:ℝ)^s) ≤ 2*Y * mean t Y s := by
  have he (j : ℕ) (hj : j ∈ S) := mass_sum s (h j hj).1 (h j hj).2.1 (h j hj).2.2.2
  rw [sum_congr rfl he,sum_comm,mean_eq,mul_sum]
  apply sum_le_sum
  intro f _
  let U := S.filter fun j => bounded f (d j)
  have h₀ := mass_nonneg hs f
  have h₁ (j : ℕ) (hj : j ∈ U) : product f ∣ d j :=
    let ⟨h',hh⟩ := mem_filter.mp hj
    product_dvd (h j h').1 (h j h').2.2.2 hh
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change (U.card:ℝ)*mass s f ≤ _
  rcases U.eq_empty_or_nonempty with hU|⟨i,hi⟩
  · rw [hU,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have hh := h i (mem_filter.mp hi).1
  have hle := (Nat.le_of_dvd hh.1 (h₁ i hi)).trans hh.2.1
  have hcount := counting hc (product_pos f) hle (show U ⊆ range Y from
    (filter_subset ..).trans hS)
    (fun j hj => (h₁ j hj).trans (h j (mem_filter.mp hj).1).2.2.1)
  apply (mul_le_mul_of_nonneg_right hcount h₀).trans_eq
  ring

end
end Goldbach.Progression
