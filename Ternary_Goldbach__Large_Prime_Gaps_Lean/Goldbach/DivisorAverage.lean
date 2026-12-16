import Goldbach.Weights.Euler
import Goldbach.Reduction

/-! # A positive proportion of dilations with bounded totient ratio

We need uniformity in a prescribed divisor d. Write the dilation as
B*d*j and discard the j with a large reciprocal prime sum. This keeps at
least half the needed dilations. The argument uses no prime distribution.
-/
namespace Goldbach.Dilates
open Finset Real Weights
noncomputable section

variable {n p j B d g : ℕ}

def ratio (n : ℕ) : ℝ := (n:ℝ)/n.totient
def chargeOf (n j : ℕ) : ℝ := ∑ p ∈ (2*n).primesLE with p ∣ j, v p
def keep (n : ℕ) := (Icc n (2*n)).filter (fun j => chargeOf n j ≤ 4)

lemma reciprocal_sum (hn : 0 < n) : ∑ p ∈ (2*n).primesLE, v p / p ≤ 1 := by
  have hs : (2*n).primesLE ⊆ Ico 2 (2*n+1) := by
    intro i hi
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hi
    exact mem_Ico.mpr ⟨hp.two_le,Nat.lt_succ_of_le hl⟩
  let f : ℕ → ℝ := fun i => -(1/((i:ℝ)-1))
  calc
    _ ≤ ∑ p ∈ Ico 2 (2*n+1), v p / p := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro i hi _
      have h : (2:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      unfold v
      have : 0 < (i:ℝ)-1 := by linarith
      positivity
    _ = ∑ p ∈ Ico 2 (2*n+1), (f (p+1)-f p) := by
      apply sum_congr rfl
      intro i hi
      have h : (2:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      have h' : 0 < (i:ℝ)-1 := by linarith
      have h'' : 0 < (i:ℝ) := by linarith
      simp only [f,v,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp; ring
    _ = f (2*n+1) - f 2 := sum_Ico_sub f (by omega)
    _ ≤ 1 := by
      simp only [f,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,add_sub_cancel_right]
      have : 0 ≤ 1/(2*(n:ℝ)) := by positivity
      linarith

lemma multiples (hn : 0 < n) (hp : 0 < p) :
    ((#({j ∈ Icc n (2*n) | p ∣ j}):ℕ):ℝ) ≤ (2:ℝ)*n/p := by
  let F := (Icc n (2*n)).filter (p ∣ ·)
  have hs (j : ℕ) (hj : j ∈ F) : 0 < j ∧ j ≤ 2*n ∧ p ∣ j := by
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact ⟨hn.trans_le hl,hu,hd⟩
  have hcard : F.card ≤ (Icc 1 (2*n/p)).card := by
    apply card_le_card_of_injOn (fun j => j/p)
    · intro j hj
      obtain ⟨h,hu,hd⟩ := hs _ hj
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr
        (by rw [one_mul]; exact Nat.le_of_dvd h hd), Nat.div_le_div_right hu⟩
    intro a ha b hb h
    dsimp at h
    exact (Nat.div_mul_cancel (hs _ ha).2.2).symm.trans
      ((congrArg (· * p) h).trans (Nat.div_mul_cancel (hs _ hb).2.2))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (by simpa using (Nat.cast_div_le (α:=ℝ) (m:=2*n) (n:=p)))

lemma charge_nn (n j : ℕ) : 0 ≤ chargeOf n j :=
  sum_nonneg fun _ h => (v_pos (primes_le _ _ (mem_filter.mp h).1)).le

lemma total_charge (hn : 0 < n) :
    ∑ j ∈ Icc n (2*n), chargeOf n j ≤ (2:ℝ)*n := by
  simp only [chargeOf,sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ (2*n).primesLE, 2*(n:ℝ)*(v p/p) := by
      apply sum_le_sum
      intro p hp
      have hpr := primes_le _ _ hp
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (multiples hn hpr.pos) (v_pos hpr).le).trans_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_of_le_one_right (by positivity) (reciprocal_sum hn)

lemma keep_many (hn : 0 < n) : n ≤ 2 * (keep n).card := by
  let T := (Icc n (2*n)).filter (fun j => ¬chargeOf n j ≤ 4)
  have h : (T.card:ℝ) * 4 ≤ 2*(n:ℝ) := by
    calc
      _ = ∑ _ ∈ T, (4:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ T, chargeOf n j :=
        sum_le_sum fun _ hj => le_of_not_ge (mem_filter.mp hj).2
      _ ≤ ∑ j ∈ Icc n (2*n), chargeOf n j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => charge_nn _ _
      _ ≤ _ := total_charge hn
  have h' : 2*T.card ≤ n := by exact_mod_cast (show 2*(T.card:ℝ) ≤ n by linarith)
  have he : (keep n).card + T.card = (Icc n (2*n)).card :=
    card_filter_add_card_filter_not (fun j => chargeOf n j ≤ 4)
  rw [Nat.card_Icc] at he
  omega

lemma factors (n : ℕ) : Primes n.primeFactors := fun _ h => Nat.prime_of_mem_primeFactors h

lemma ratio_le {a b : ℕ} (hd : a ∣ b) (ha : 0 < a) (hb : 0 < b) :
    ratio a ≤ ratio b := by
  rw [ratio,ratio,←euler_totient ha,←euler_totient hb]
  exact euler_mono (factors b) (Nat.primeFactors_mono hd hb.ne')

lemma ratio_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ratio (a*b) ≤ ratio a * ratio b := by
  rw [ratio,ratio,ratio,←euler_totient (Nat.mul_pos ha hb),←euler_totient ha,
    ←euler_totient hb,Nat.primeFactors_mul ha.ne' hb.ne']
  have hu : Primes (a.primeFactors ∪ b.primeFactors) :=
    fun _ h => (mem_union.mp h).elim (factors _ _) (factors _ _)
  have hi : 1 ≤ euler (a.primeFactors ∩ b.primeFactors) :=
    one_le_prod₀ (fun _ h => le_add_of_nonneg_right (v_pos (factors _ _ (mem_inter.mp h).1)).le)
  exact (le_mul_of_one_le_right (euler_pos hu).le hi).trans_eq prod_union_inter

lemma ratio_keep (hn : 0 < n) (hj : j ∈ keep n) : ratio j ≤ exp 4 := by
  obtain ⟨h,h₄⟩ := mem_filter.mp hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
  have hj0 := hn.trans_le h₁
  rw [ratio,←euler_totient hj0]
  apply (prod_bound (b:=v) (fun _ h => (v_pos (factors _ _ h)).le)).trans
  apply exp_le_exp.mpr
  apply le_trans _ h₄
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hj0 hd).trans h₂,hpr⟩,hd⟩
  intro p hp _
  exact (v_pos (primes_le _ _ (mem_filter.mp hp).1)).le

def bound (B : ℕ) := ratio B * exp 4

lemma bound_pos (hB : 0 < B) : 0 < bound B := by
  rw [bound,ratio,←euler_totient hB]
  exact mul_pos (euler_pos (factors _)) (exp_pos _)

lemma dilation_ratio (hB : 0 < B) (hd : 0 < d) (hn : 0 < n) (hj : j ∈ keep n)
    (hg : 0 < g) (hg' : g ∣ B * (d*j) * B) :
    ratio g ≤ bound B * ratio d := by
  have hj0 := hn.trans_le (mem_Icc.mp (mem_filter.mp hj).1).1
  have hprod := Nat.mul_pos hB (Nat.mul_pos hd hj0)
  have hs : g.primeFactors ⊆ (B*(d*j)).primeFactors := by
    intro p hp
    obtain ⟨hpr,hpg,_⟩ := Nat.mem_primeFactors.mp hp
    have hp' : p ∣ B*(d*j) := (hpr.dvd_mul.mp (hpg.trans hg')).elim id
      (fun h => dvd_mul_of_dvd_left h _)
    exact Nat.mem_primeFactors.mpr ⟨hpr,hp',hprod.ne'⟩
  have hrg : ratio g ≤ ratio (B*(d*j)) := by
    rw [ratio,ratio,←euler_totient hg,←euler_totient hprod]
    exact euler_mono (factors _) hs
  have hn' : 0 ≤ ratio d := by unfold ratio; positivity
  have hb' : 0 ≤ ratio B := by unfold ratio; positivity
  apply (hrg.trans (ratio_mul hB (Nat.mul_pos hd hj0))).trans
  rw [bound,mul_assoc,mul_comm (exp 4)]
  exact mul_le_mul_of_nonneg_left ((ratio_mul hd hj0).trans
    (mul_le_mul_of_nonneg_left (ratio_keep hn hj) hn')) hb'

end
end Goldbach.Dilates
