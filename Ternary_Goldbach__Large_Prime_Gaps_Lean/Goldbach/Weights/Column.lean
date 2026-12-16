import Goldbach.Weights.Support

/-! # The local residual basis and its first two moments -/
namespace Goldbach.Weights
open Finset
noncomputable section

def psi (t : ℝ) (r n : ℕ) : ℝ := if n = r then -1 else t

def mon (t : ℝ) (roots : Flag → ℕ) (A : Flags) (n : ℕ) :=
  ∏ i ∈ A, psi t (roots i) n

def block (t : ℝ) (roots : Flag → ℕ) (T : Finset ℕ) (χ : ℕ → ℂ) (A B : Flags) :=
  (∑ n ∈ T, χ n * (mon t roots A n : ℂ) * mon t roots B n) / T.card

/-- t = 1/(p−1). The sampling set can contain p or p−1 residues. -/
structure Column (U : Flags) (t : ℝ) (r : Flag → ℕ) (T : Finset ℕ) : Prop where
  nonempty : T.Nonempty
  pos : 0 < t
  small : t ≤ 1
  count : (T.card:ℝ) * t = 1 + t ∨ (T.card:ℝ) * t = 1
  mem : ∀ a ∈ U, r a ∈ T
  inj : Set.InjOn r U

lemma psi_abs {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) (r n : ℕ) :
    |psi t r n| ≤ 1 := by
  unfold psi
  split
  · norm_num
  rwa [abs_of_nonneg ht]

lemma abs_mon_le {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) (r : Flag → ℕ)
    (A B : Flags) (n : ℕ) :
    |mon t r A n| * |mon t r B n| ≤ |mon t r (A ∪ B) n| := by
  unfold mon
  rw [← abs_mul, ← prod_union_inter, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => psi_abs ht h _ _)

namespace Column
variable {U A B : Flags} {t : ℝ} {r : Flag → ℕ} {T : Finset ℕ}
  (H : Column U t r T)
include H

lemma card_pos_real : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr H.nonempty)
lemma one : 1 ≤ (T.card:ℝ) * t := by rcases H.count with h|h <;> linarith [H.pos]

lemma mon_le (hA : A ⊆ U) (n : ℕ) :
    |mon t r A n| ≤ t^A.card +
      ∑ i ∈ A, if n = r i then t^(A.card-1) else 0 := by
  have ht := H.pos
  unfold mon
  by_cases he : ∃ i ∈ A, n = r i
  · obtain ⟨i,hi,hn⟩ := he
    rw [← prod_erase_mul _ _ hi,abs_mul, psi, ite_eq_left hn,abs_neg,abs_one,mul_one]
    have he' : ∏ j ∈ A.erase i, psi t (r j) n = t^(A.card-1) := by
      rw [← card_erase_of_mem hi]
      apply prod_eq_pow_card
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact ite_eq_right (fun h => hne (H.inj (hA hj) (hA hi) (h.symm.trans hn)))
    rw [he',abs_of_nonneg (by positivity)]
    apply le_add_of_nonneg_of_le (by positivity)
    refine le_trans ?_ (single_le_sum (f:=fun j => if n=r j then t^(A.card-1) else 0)
      (fun _ _ => by split <;> positivity) hi)
    rw [ite_eq_left hn]
  push Not at he
  have hh : ∏ j ∈ A, psi t (r j) n = t^A.card :=
    prod_eq_pow_card fun j hj => ite_eq_right (he _ hj)
  rw [hh,abs_of_nonneg (by positivity)]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> positivity)

theorem block_le (χ : ℕ → ℂ) (hχ : ∀ n ∈ T, ‖χ n‖ ≤ 1)
    (hA : A ⊆ U) (hB : B ⊆ U) :
    ‖block t r T χ A B‖ ≤ (U.card + 1:ℝ) * t^(A ∪ B).card := by
  let V := A ∪ B
  have hV : V ⊆ U := union_subset hA hB
  have ht := H.pos
  rw [block,norm_div,Complex.norm_natCast,div_le_iff₀ H.card_pos_real]
  calc
    _ ≤ ∑ n ∈ T, (t^V.card + ∑ i ∈ V, if n = r i then t^(V.card-1) else 0) := by
      apply norm_sum_le_of_le
      intro n hn
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (hχ n hn)).trans
        ((abs_mon_le ht.le H.small r A B n).trans (H.mon_le hV n))
    _ = (T.card:ℝ)*t^V.card + V.card*t^(V.card-1) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
      congr 1
      rw [←nsmul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro i hi
      rw [sum_ite_eq',ite_eq_left (H.mem _ (hV hi))]
    _ ≤ _ := by
      change _ ≤ (U.card + 1:ℝ) * t^V.card * T.card
      have hcard : (V.card:ℝ) ≤ U.card := by exact_mod_cast card_le_card hV
      by_cases hz : V.card = 0
      · rw [hz]
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) U.card,H.card_pos_real]
      have hu : t^(V.card-1) ≤ t^V.card * T.card := by
        have hp := mul_le_mul_of_nonneg_left H.one (show 0 ≤ t^(V.card-1) by positivity)
        have hh : t^V.card = t^(V.card-1)*t := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
        rw [hh]
        linarith
      linarith only [mul_le_mul hcard hu (by positivity) (Nat.cast_nonneg _)]

lemma block_empty : block t r T (fun _ => 1) ∅ ∅ = 1 := by
  have ht := H.card_pos_real
  have hh : (T.card:ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mp ht).ne'
  simp [block,mon,hh]

lemma first_moment {i : Flag} (hi : i ∈ U) :
    ‖block t r T (fun _ => 1) {i} ∅‖ ≤ t^2 := by
  have h := H.mem i hi
  have ht := H.pos
  have he : (∑ n ∈ T, psi t (r i) n) = (T.card:ℝ)*t-(1+t) := by
    have he' (n : ℕ) : psi t (r i) n = t - (if n = r i then 1+t else 0) := by
      unfold psi; split <;> ring
    simp_rw [he']
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq', ite_eq_left h]
  have hh : block t r T (fun _ => 1) {i} ∅ =
      (↑(((T.card:ℝ)*t-(1+t))/T.card : ℝ) : ℂ) := by
    rw [←he]
    simp [block,mon]
  rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos H.card_pos_real,
    div_le_iff₀ H.card_pos_real]
  rcases H.count with hc|hc
  · rw [hc,sub_self,abs_zero]; positivity
  rw [hc,show (1:ℝ)-(1+t) = -t by ring,abs_neg,abs_of_pos ht]
  linarith only [congrArg (fun a : ℝ => a*t) hc]

lemma second_moment {i : Flag} (hi : i ∈ U) :
    ‖block t r T (fun _ => 1) {i} {i} - (t:ℂ)‖ ≤ t^2 := by
  have h := H.mem i hi
  have ht := H.pos
  have he : (∑ n ∈ T, psi t (r i) n * psi t (r i) n) =
      (T.card:ℝ)*t^2+(1-t^2) := by
    have he' (n : ℕ) : psi t (r i) n * psi t (r i) n =
        t^2 + (if n = r i then 1-t^2 else 0) := by unfold psi; split <;> ring
    simp_rw [he']
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq', ite_eq_left h]
  have hh : block t r T (fun _ => 1) {i} {i} =
      (↑(((T.card:ℝ)*t^2+(1-t^2))/T.card : ℝ) : ℂ) := by
    rw [←he]
    simp [block,mon]
  rw [hh, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    div_sub' (by exact_mod_cast (card_pos.mpr H.nonempty).ne' : (T.card:ℝ) ≠ 0),
    abs_div,abs_of_pos H.card_pos_real,div_le_iff₀ H.card_pos_real]
  rw [abs_le]
  rcases H.count with hc|hc <;> constructor <;>
    nlinarith only [ht,H.small,hc,congrArg (fun a : ℝ => a*t) hc,sq_nonneg (t-1),sq_nonneg t]

/-- The near-diagonal comparison at an untwisted prime. -/
theorem principal {v : Flag → ℝ} (hv : ∀ i ∈ U, v i = t) (hs : (U.card:ℝ)*(4*t) ≤ 1) :
    (∑ A ∈ U.powerset, ∑ B ∈ U.powerset,
      ‖block t r T (fun _ => 1) A B - diag v A B‖) ≤ 20*(U.card + 2:ℝ)^3 * t^2 := by
  apply principal_norm U H.pos.le hs (fun A B => block t r T (fun _ => 1) A B - diag v A B)
  · rw [H.block_empty]; simp [diag]
  · intro A hA B hB hab
    obtain ⟨i,hi⟩ := card_eq_one.mp hab
    have hi' := (union_subset hA hB) (show i ∈ A ∪ B by rw [hi]; simp)
    have ha : A ⊆ {i} := hi ▸ subset_union_left (s₂ := B)
    have hb : B ⊆ {i} := hi ▸ subset_union_right (s₁ := A)
    rcases subset_singleton_iff.mp ha with rfl | rfl <;>
      rcases subset_singleton_iff.mp hb with rfl | rfl
    · simp at hi
    · have hh : block t r T (fun _ => 1) ∅ {i} = block t r T (fun _ => 1) {i} ∅ :=
        by simp [block,mon]
      simpa [hh,diag] using H.first_moment hi'
    · simpa [diag] using H.first_moment hi'
    · simpa [diag,hv i hi'] using H.second_moment hi'
  intro A hA B hB
  have hb := H.block_le (fun _ => 1) (by simp) hA hB
  have hd : ‖diag v A B‖ ≤ t^(A ∪ B).card := by
    rw [diag]
    split
    · next he =>
      subst B
      rw [union_idempotent, prod_eq_pow_card (fun i hi => hv i (hA hi)),
        Complex.norm_of_nonneg (pow_nonneg H.pos.le _)]
    have := H.pos
    rw [norm_zero]; positivity
  exact (norm_sub_le ..).trans (by linarith only [hb,hd])

theorem twisted {χ : ℕ → ℂ} (hχ : ∀ n ∈ T, ‖χ n‖ ≤ 1)
    (h0 : ‖∑ n ∈ T, χ n‖ ≤ 1) (hs : (U.card:ℝ)*(4*t) ≤ 1) :
    (∑ A ∈ U.powerset, ∑ B ∈ U.powerset, ‖block t r T χ A B‖) ≤
      9 * (U.card + 2:ℝ)^2 * t := by
  apply twisted_norm U H.pos.le hs
  · simp only [block,mon,prod_empty,Complex.ofReal_one,mul_one,norm_div,Complex.norm_natCast]
    rw [div_le_iff₀ H.card_pos_real,mul_comm]
    exact h0.trans H.one
  intro A hA B hB
  exact (H.block_le χ hχ hA hB).trans
    (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg H.pos.le _))

end Column
end
end Goldbach.Weights
