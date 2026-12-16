import Goldbach.Weights.Size
import Goldbach.Weights.Column

/-! # Bounds required of the two sets of sieving primes -/
namespace Goldbach.Weights
open Finset Real
noncomputable section

def slots (k : ℕ) (x : ℝ) (B : Finset ℕ) (p : ℕ) := (k:ℝ) + if p ∈ B then x else 0
def localError (m : ℝ) (p : ℕ) := 20*(m+2)^3 * v p ^ 2
def err (U : Flags) (p : ℕ) := 20*((col U p).card + 2:ℝ)^3 * v p ^ 2

lemma err_nn (U : Flags) (p : ℕ) : 0 ≤ err U p := by unfold err; positivity

lemma err_mono {V U : Flags} (h : V ⊆ U) (p : ℕ) : err V p ≤ err U p := by
  unfold err
  have hs : col V p ⊆ col U p := filter_subset_filter _ h
  gcongr

def FourierReady (P : Finset ℕ) (U : Flags) : Prop :=
  ∀ p ∈ P, 9 * ((col U p).card + 2:ℝ)^2 * v p ≤ (p:ℝ)^(-(4/5:ℝ))

structure LocalScale (P B : Finset ℕ) (k : ℕ) (x : ℝ) : Prop where
  pos : 1 ≤ x
  primes : Primes P
  sub : B ⊆ P
  sparse : ∀ p ∈ P, slots k x B p * (4*v p) ≤ 1
  ready : ∀ p ∈ P, 9 * (slots k x B p + 2)^2 * v p ≤ (p:ℝ)^(-(4/5:ℝ))
  total : (∑ p ∈ P, localError (slots k x B p) p) ≤ 1/100
  large : (∑ p ∈ B, localError (slots k x B p) p) ≤ 1/x^20

structure Fits (P B : Finset ℕ) (k : ℕ) (x : ℝ) (U : Flags) : Prop where
  cols : HasCols U P
  card : ∀ p ∈ P, ((col U p).card:ℝ) ≤ slots k x B p

variable {P B I J : Finset ℕ} {x : ℝ} {k : ℕ} {U V : Flags}

lemma Fits.subset (h : Fits P B k x U) (hs : V ⊆ U) : Fits P B k x V :=
  ⟨fun i hi => h.cols i (hs hi), fun p hp =>
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans (h.card p hp)⟩

lemma slots_nonneg (hx : 0 ≤ x) (B : Finset ℕ) (k p : ℕ) : 0 ≤ slots k x B p := by
  unfold slots; split <;> positivity

lemma fit_pair (P : Finset ℕ) (hb : B ⊆ P)
    (hi : I.card ≤ k) (hj : (J.card:ℝ) ≤ x) :
    Fits P B k x ((I ×ˢ P) ∪ (J ×ˢ B)) := by
  constructor
  · intro u hu
    rcases mem_union.mp hu with h|h
    · exact (mem_product.mp h).2
    exact hb (mem_product.mp h).2
  intro p hp
  by_cases h : p ∈ B
  · have hs : col ((I ×ˢ P) ∪ (J ×ˢ B)) p ⊆ (I ∪ J) ×ˢ ({p} : Finset ℕ) := by
      intro i h'
      obtain ⟨hu,he⟩ := mem_slice.mp h'
      exact mem_product.mpr ⟨(mem_union.mp hu).elim
        (fun hh => mem_union_left _ (mem_product.mp hh).1)
        (fun hh => mem_union_right _ (mem_product.mp hh).1),mem_singleton.mpr he⟩
    have hc := card_le_card hs
    rw [card_product,card_singleton,mul_one] at hc
    rw [slots,ite_eq_left h]
    exact (Nat.cast_le.mpr (hc.trans (card_union_le ..))).trans
      (by rw [Nat.cast_add]; exact add_le_add (Nat.cast_le.mpr hi) hj)
  have hs : col ((I ×ˢ P) ∪ (J ×ˢ B)) p ⊆ I ×ˢ ({p} : Finset ℕ) := by
    intro i h'
    obtain ⟨hu,he⟩ := mem_slice.mp h'
    rcases mem_union.mp hu with h'|h'
    · exact mem_product.mpr ⟨(mem_product.mp h').1,mem_singleton.mpr he⟩
    exact (h (he ▸ (mem_product.mp h').2)).elim
  have hc := card_le_card hs
  rw [card_product,card_singleton,mul_one] at hc
  rw [slots,ite_eq_right h,add_zero]
  exact_mod_cast hc.trans hi

lemma fit_bad (P : Finset ℕ) (hb : B ⊆ P) (k : ℕ) (hj : (J.card:ℝ) ≤ x) :
    Fits P B k x (J ×ˢ B) :=
  (fit_pair P hb (show (∅:Finset ℕ).card ≤ k from Nat.zero_le _) hj).subset subset_union_right

lemma cost_sum_le (hp : Primes P) (hU : HasCols U P) :
    costSum U ≤ ∑ p ∈ P, err U p := by
  rw [costSum,← sum_fiberwise_of_maps_to (g:=Prod.snd) hU]
  apply sum_le_sum
  intro p h
  have hh : (2:ℝ) ≤ p := by exact_mod_cast (hp _ h).two_le
  have h1 : 1/(p:ℝ)^2 ≤ v p ^ 2 := by
    rw [v,div_pow,one_pow]
    have : 0 < (p:ℝ)-1 := by linarith
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith)
  have hb : ((col U p).card:ℝ) ≤ 20*((col U p).card+2:ℝ)^3 := by
    apply sub_nonneg.mp
    ring_nf; positivity
  calc
    _ = ∑ _ ∈ col U p, 1 / (p:ℝ)^2 := by
      apply sum_congr rfl
      intro a ha; rw [(mem_filter.mp ha).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul hb h1 (by positivity) (by positivity)

namespace LocalScale
variable (H : LocalScale P B k x)
include H

omit H in
lemma err_le (hU : Fits P B k x U) {p : ℕ} (hp : p ∈ P) :
    err U p ≤ localError (slots k x B p) p := by
  unfold err localError
  have := hU.card p hp
  gcongr

lemma err_total (hU : Fits P B k x U) : (∑ p ∈ P, err U p) ≤ 1/100 :=
  (sum_le_sum fun _ hp => err_le hU hp).trans H.total

lemma err_large (hU : Fits P B k x U) : (∑ p ∈ B, err U p) ≤ 1/x^20 :=
  (sum_le_sum fun _ hp => err_le hU (H.sub hp)).trans H.large

lemma cost_sum (hU : Fits P B k x U) : costSum U ≤ 1 :=
  (cost_sum_le H.primes hU.cols).trans ((H.err_total hU).trans (by norm_num))

lemma exp_bound (hU : Fits P B k x U) :
    exp (∑ p ∈ P, err U p) ≤ 1 + 1/50 := by
  exact (exp_le_exp.mpr (H.err_total hU)).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

lemma fourier (hU : Fits P B k x U) : FourierReady P U := by
  intro p hp
  apply le_trans _ (H.ready p hp)
  have := v_pos (H.primes p hp)
  have hc := hU.card p hp
  gcongr

lemma roots (hU : Fits P B k x U) {r : Flag → ℕ} {w : Law}
    (hmem : ∀ p ∈ P, ∀ i ∈ col U p, r i ∈ w.region p)
    (hinj : ∀ p ∈ P, Set.InjOn r (col U p)) : RegularRoots P U r w := by
  refine ⟨H.primes,hU.cols,hmem,hinj,?_⟩
  intro p hp
  exact (mul_le_mul_of_nonneg_right (hU.card p hp)
    (mul_nonneg (by norm_num) (v_pos (H.primes _ hp)).le)).trans (H.sparse p hp)

end LocalScale
end
end Goldbach.Weights
