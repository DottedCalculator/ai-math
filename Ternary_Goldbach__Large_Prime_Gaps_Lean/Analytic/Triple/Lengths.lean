import Analytic.Triple.Engine
import Goldbach.Triple.Residues

/-! # Counting gap lengths across dilations -/
namespace Goldbach.Triple
open Finset Real Filter Weights
noncomputable section

def fixed (K : ℕ) := (2*(K+1)).factorial
def stretch (K j : ℕ) := fixed K*j
def widthMax (K j : ℕ) := stretch K j*fixed K

lemma fixed_pos (K : ℕ) : 0 < fixed K := Nat.factorial_pos _

lemma fixed_multiple {p K : ℕ} (hp : 0 < p) (h : p ≤ 2*(K+1)) : p ∣ fixed K :=
  Nat.dvd_factorial hp h

lemma stretch_pos {j : ℕ} (K : ℕ) (hj : 0 < j) : 0 < stretch K j :=
  Nat.mul_pos (fixed_pos K) hj

lemma width_pos {j : ℕ} (K : ℕ) (hj : 0 < j) : 0 < widthMax K j :=
  Nat.mul_pos (stretch_pos K hj) (fixed_pos K)

lemma step {K j : ℕ} (hk : 2 ≤ K) (hj : 0 < j) : Step K (stretch K j) (widthMax K j) := by
  have hdiv : K ∣ fixed K := fixed_multiple (by omega) (by omega)
  refine ⟨stretch_pos K hj,dvd_mul_right ..,
    Nat.mul_le_mul_left _ (Nat.le_of_dvd (fixed_pos K) hdiv),
    fun i hp hi => mul_dvd_mul_left _ (fixed_multiple hp (by omega)),?_⟩
  intro p hp h
  exact (hp.dvd_mul.mp h).elim id (fun h => dvd_mul_of_dvd_left h j)

lemma fixed_plan {K j N : ℕ} (hk : 2 ≤ K) (hj : 0 < j)
    (hn : 2 ≤ N) (ho : Odd N) (q : ℕ) :
    ∃ z, Signs N (widthMax K j) z ∧
      Nonempty (Plan N (widthMax K j) q z (positions (stretch K j) K)) := by
  apply plan (width_pos K hj) hn ho
  · intro p hp h
    rw [positions_card (stretch_pos K hj)] at h
    exact dvd_mul_of_dvd_right (fixed_multiple hp.pos h) _
  exact fun p hp hd _ hi => (step hk hj).allowed hp hd hi

def proportion (τ : ℝ) (K : ℕ) := τ / (8*(fixed K:ℝ)^3)

lemma proportion_pos {τ : ℝ} (hτ : 0 < τ) (K : ℕ) : 0 < proportion τ K := by
  have := fixed_pos K
  unfold proportion; positivity

structure Scales (K : ℕ) (Y τ : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  count : 2*proportion τ K * Y * fixed K ≤ n
  low : ∀ j ∈ Icc n (2*n), τ*Y/4 ≤ widthMax K j
  high : ∀ j ∈ Icc n (2*n), (widthMax K j:ℝ) ≤ τ*Y
  gap : ∀ j ∈ Icc n (2*n), proportion τ K*Y < stretch K j

variable {K j n : ℕ} {Y τ : ℝ}

lemma scales (K : ℕ) (ht : 0 < τ) (hy : 4*(fixed K:ℝ)^2/τ ≤ Y) :
    ∃ n, Scales K Y τ n := by
  have hb : 0 < (fixed K:ℝ) := by exact_mod_cast fixed_pos K
  have hy0 := lt_of_lt_of_le (by positivity) hy
  let x := τ*Y/(2*(fixed K:ℝ)^2)
  let n := ⌊x⌋₊
  have hx : 2 ≤ x := by
    rw [show x = _ from rfl,le_div_iff₀ (by positivity)]
    linarith [(div_le_iff₀ ht).mp hy]
  have hl : τ*Y/4 ≤ (fixed K:ℝ)^2*n := by
    have he := Nat.lt_floor_add_one x
    have hv : x/2 ≤ (n:ℝ) := by unfold n; linarith
    rw [show x = τ*Y/(2*(fixed K:ℝ)^2) from rfl,div_right_comm,
      div_le_iff₀ (by positivity)] at hv
    linarith
  have hu := (le_div_iff₀ (by positivity)).mp
    (show (n:ℝ) ≤ τ*Y/(2*(fixed K:ℝ)^2) from Nat.floor_le (by linarith : 0 ≤ x))
  have hp : 0 < n := Nat.floor_pos.mpr (by linarith)
  have hcount : 2*proportion τ K * Y * fixed K ≤ n := by
    unfold proportion
    field_simp
    linarith only [hl]
  refine ⟨n,hp,hcount,?_,?_,?_⟩
  · intro j hj
    have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hj).1) (sq_nonneg (fixed K:ℝ))
    unfold widthMax stretch
    push_cast
    linarith only [hl,he]
  · intro j hj
    have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hj).2) (sq_nonneg (fixed K:ℝ))
    unfold widthMax stretch
    push_cast at *
    linarith only [hu,he]
  intro j hj
  have hp' := mul_pos (proportion_pos ht K) hy0
  have hb' : 1 ≤ (fixed K:ℝ) := by exact_mod_cast fixed_pos K
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr
    ((mem_Icc.mp hj).1.trans (Nat.le_mul_of_pos_left _ (fixed_pos K))))
  linarith only [hcount,hp',le_mul_of_one_le_right hp'.le hb']

theorem collect (h : Scales K Y τ n) (ht : τ ≤ 1) (hy : 0 < Y)
    {T : Finset ℕ} (hT : T ⊆ Icc n (2*n)) (hcard : n ≤ 2*T.card)
    (P : ℕ → Prop)
    (hm : ∀ j ∈ T, ∃ g : ℕ, stretch K j ∣ g ∧ stretch K j ≤ g ∧
      g ≤ widthMax K j ∧ P g) :
    ∃ G, Lengths Y (proportion τ K) G ∧ ∀ g ∈ G, P g := by
  classical
  choose! f hf using hm
  have he : T.card ≤ (T.image f).card * fixed K := by
    apply count_dilates (fixed_pos K)
    intro j hj
    obtain ⟨h₁,h₂,h₃,_⟩ := hf j hj
    exact ⟨h.pos.trans_le (mem_Icc.mp (hT hj)).1,h₁,h₂,h₃⟩
  refine ⟨T.image f,⟨?_,?_,?_⟩,?_⟩
  · have hb : 0 < (fixed K:ℝ) := by exact_mod_cast fixed_pos K
    have h₁ : (n:ℝ) ≤ 2*((T.image f).card * (fixed K:ℝ)) :=
      by exact_mod_cast (hcard.trans (Nat.mul_le_mul_left 2 he))
    apply le_of_mul_le_mul_right _ hb
    linarith only [h.count,h₁]
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    have hd : 2 ∣ fixed K := fixed_multiple (by decide) (by omega)
    exact even_iff_two_dvd.mpr ((dvd_mul_of_dvd_left hd j).trans (hf _ hj).1)
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    obtain ⟨_,hl,hu,_⟩ := hf _ hj
    exact ⟨(h.gap _ (hT hj)).le.trans (Nat.cast_le.mpr hl),
      (Nat.cast_le.mpr hu).trans ((h.high _ (hT hj)).trans (mul_le_of_le_one_left hy.le ht))⟩
  intro g hg
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
  exact (hf _ hj).2.2.2

end
end Goldbach.Triple
