import Goldbach.Sieve
import Goldbach.Strings.Ramsey

/-! # Extracting a string of consecutive isolated primes in a clean window -/
namespace Goldbach.Strings
open Finset
noncomputable section

def Apart (T : Finset ℕ) (R : ℝ) :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R < |(i:ℝ) - j|

structure Block (σ : Side) (R : ℝ) (U : Finset ℕ) (x : ℕ) : Prop where
  prime : ∀ i ∈ U, (σ.atPos x i).Prime
  isolated : ∀ i ∈ U, Isolated (σ.atPos x i) R
  between : ∀ i ∈ U, ∀ j ∈ U, ∀ p : ℕ, σ.atPos x i < p → p < σ.atPos x j → p.Prime →
    ∃ a ∈ U, p = σ.atPos x a

variable {σ : Side} {S T U : Finset ℕ} {x i j D m : ℕ} {R : ℝ}

lemma initial (h : m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∀ i ∈ T, ∀ j ∈ S, j < i → j ∈ T := by
  obtain ⟨T₀,hT₀,ht₀⟩ := exists_subset_card_eq h
  obtain ⟨T,hT,hmin⟩ := exists_min_image (S.powersetCard m)
    (fun T => ∑ x ∈ T, x) ⟨T₀,mem_powersetCard.mpr ⟨hT₀,ht₀⟩⟩
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
  refine ⟨T,hsub,hcard,?_⟩
  intro i hi j hj hji
  by_contra hn
  have hj' : j ∉ T.erase i := fun h => hn (mem_erase.mp h).2
  have ht : insert j (T.erase i) ∈ S.powersetCard m := by
    refine mem_powersetCard.mpr ⟨insert_subset hj ((erase_subset ..).trans hsub),?_⟩
    rw [card_insert_of_notMem hj',card_erase_of_mem hi]
    have := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    omega
  have he := hmin _ ht
  rw [sum_insert hj',← add_sum_erase T (fun x => x) hi] at he
  omega

lemma endpoint_dist (σ : Side) (hi : i ≤ x) (hj : j ≤ x) :
    |(σ.atPos x i:ℝ) - σ.atPos x j| = |(i:ℝ)-j| := by
  cases σ with
  | first => simp [Side.atPos]
  | second =>
    simp only [Side.atPos,Nat.cast_sub hi,Nat.cast_sub hj]
    rw [show (x:ℝ)-i-(x-j) = j-i by ring,abs_sub_comm]

lemma isolated (h : Clean σ x D T) (hx : D ≤ x) (hb : ∀ i ∈ T, i ≤ D)
    (hs : Apart T R) (hr : R < D) (hi : i ∈ T) : Isolated (σ.atPos x i) R := by
  intro p hp hn
  have hiD := hb _ hi
  by_cases hw : inWindow x D p
  · obtain ⟨j,hj,rfl⟩ := h p hw hp
    rw [endpoint_dist _ ((hb _ hj).trans hx) (hiD.trans hx)]
    exact hs j hj i hi (fun he => hn (he ▸ rfl))
  have he : p+D ≤ σ.atPos x i ∨ σ.atPos x i + D ≤ p := by
    unfold inWindow at hw
    cases σ <;> simp only [Side.atPos] <;> omega
  rcases he with he|he
  · have hh : (p:ℝ)+D ≤ σ.atPos x i := by exact_mod_cast he
    linarith [neg_le_abs ((p:ℝ)-σ.atPos x i)]
  have hh : (σ.atPos x i:ℝ)+D ≤ p := by exact_mod_cast he
  linarith [le_abs_self ((p:ℝ)-σ.atPos x i)]

lemma block_of_clean (h : Clean σ x D T) (hx : D ≤ x) (hb : ∀ i ∈ T, i ≤ D)
    (hs : Apart T R) (hr : R < D) (hc : m ≤ (primesAt σ x T).card) :
    ∃ U ∈ T.powersetCard m, Block σ R U x := by
  obtain ⟨U,hu,hm,hinit⟩ := initial hc
  have hU : U ⊆ T := hu.trans (filter_subset ..)
  refine ⟨U,mem_powersetCard.mpr ⟨hU,hm⟩,fun i hi => (mem_filter.mp (hu hi)).2,
    fun i hi => isolated h hx hb hs hr (hU hi),?_⟩
  intro i hi j hj p hp hp' hpr
  have hii := hb i (hU hi)
  have hjj := hb j (hU hj)
  have hw : inWindow x D p := by
    cases σ <;> simp only [Side.atPos] at * <;> unfold inWindow <;> omega
  obtain ⟨a,ha,rfl⟩ := h p hw hpr
  have ha' : a ∈ primesAt σ x T := mem_filter.mpr ⟨ha,hpr⟩
  have haa := hb a ha
  refine ⟨a,?_,rfl⟩
  cases σ with
  | first =>
    apply hinit _ hj _ ha'
    simp only [Side.atPos] at hp'; omega
  | second =>
    apply hinit _ hi _ ha'
    simp only [Side.atPos] at hp; omega

end
end Goldbach.Strings
