import Analytic.Triple.Divisors
import OAI.NumberTheory.EgyptianFractions.MinorArcApproximation

/-!
# One strip of rational approximations on a Fourier grid

In the same strip the approximation errors lie in a common interval
of length one. Two rows with a common column therefore determine a
unique rational difference, independently of the common column.
-/
namespace Goldbach.Triple
open Finset Real OAI.Problem337.MinorArc
noncomputable section

def Near (m i j : ℕ) (v : ℚ) := |(i:ℝ)-j-m*v| < 1

lemma near_unique {m i j t : ℕ} (hm : 2*t^256 ≤ m) (_ht : 0 < t)
    {v w : ℚ} (hv : Near m i j v) (hw : Near m i j w)
    (hd : v.den ≤ t^128) (he : w.den ≤ t^128) : v = w := by
  by_contra h
  have h₁ := rational_separation h
  have h₂ : (2:ℝ) * (v.den*w.den:ℝ) ≤ m := by
    have he' : 2*(v.den*w.den) ≤ m := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hd he)).trans
      (by rw [←pow_add]; exact hm)
    exact_mod_cast he'
  have h₃ : (2:ℝ) ≤ m*|(v:ℝ)-w| := by
    have hd₀ := v.den_pos
    have he₀ := w.den_pos
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m))
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    exact h₂
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),←abs_mul] at h₃
  obtain ⟨h₄,h₅⟩ := abs_lt.mp hv
  obtain ⟨h₆,h₇⟩ := abs_lt.mp hw
  exact h₃.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

lemma near_card {m i d : ℕ} {v : ℕ → ℚ} {J : Finset ℕ} (hd : 0 < d)
    (h : ∀ j ∈ J, Near m i j (v j) ∧ -4 ≤ v j ∧ v j ≤ 4 ∧ (v j).den = d) :
    J.card ≤ 18*d := by
  let V := range (9*d) ×ˢ range 2
  have hq : 0 < (d:ℚ) := by positivity
  have he : J.card ≤ V.card := by
    apply card_le_card_of_injOn (fun j => (⌊(d:ℚ)*(v j+4)⌋₊,j%2))
    · intro j hj
      obtain ⟨_,hl,hu,_⟩ := h j hj
      refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
      rw [Nat.floor_lt (mul_nonneg hq.le (by linarith)),Nat.cast_mul,Nat.cast_ofNat]
      nlinarith
    intro j hj k hk he
    obtain ⟨hf,hmod⟩ := Prod.mk.inj he
    obtain ⟨ha,hl,_,hs⟩ := h j hj
    obtain ⟨hb,hl',_,hs'⟩ := h k hk
    have heq : v j+4 = v k+4 := by
      apply Rational.frac_unique hd (by linarith) (by linarith) _ hf
      rw [show v j + 4 - (v k + 4) = v j - v k by ring]
      exact Rational.same_den hs hs'
    rw [add_right_cancel heq] at ha
    obtain ⟨a,b⟩ := abs_lt.mp ha
    obtain ⟨c,d'⟩ := abs_lt.mp hb
    have h₁ : j < k+2 := by exact_mod_cast (show (j:ℝ)<k+2 by linarith)
    have h₂ : k < j+2 := by exact_mod_cast (show (k:ℝ)<j+2 by linarith)
    omega
  apply he.trans_eq
  rw [show V = _ from rfl,card_product,card_range,card_range]
  ring

structure Strip (m t : ℕ) (a : ℝ) where
  useAt : ℕ → ℕ → Prop
  r : ℕ → ℕ → ℚ
  small : ∀ i k, useAt i k → (r i k).den ≤ t^64
  bound : ∀ i k, useAt i k → -2 ≤ r i k ∧ r i k ≤ 2
  location : ∀ i k, useAt i k →
    a ≤ (i:ℝ)-k-m*r i k ∧ (i:ℝ)-k-m*r i k < a+1

namespace Strip
open Classical
variable {m t i j k : ℕ} {a C : ℝ} (B : Strip m t a)

def val (i k : ℕ) := if B.useAt i k then 1/((B.r i k).den:ℝ) else 0

def dot (T : Finset ℕ) (i j : ℕ) := ∑ k ∈ T, B.val i k * B.val j k

def shared (T : Finset ℕ) (i j : ℕ) := T.filter (fun k => B.useAt i k ∧ B.useAt j k)

lemma val_nn (i j : ℕ) : 0 ≤ B.val i j := by unfold val; split <;> positivity

lemma dot_nn (T : Finset ℕ) (i j : ℕ) : 0 ≤ B.dot T i j :=
  sum_nonneg fun _ _ => mul_nonneg (B.val_nn ..) (B.val_nn ..)

lemma location_diff (hi : B.useAt i k) (hj : B.useAt j k) :
    Near m i j (B.r i k - B.r j k) ∧ -4 ≤ B.r i k - B.r j k ∧
      B.r i k - B.r j k ≤ 4 ∧ (B.r i k - B.r j k).den ≤ t^128 := by
  obtain ⟨ha,hb⟩ := B.location _ _ hi
  obtain ⟨hc,hd⟩ := B.location _ _ hj
  obtain ⟨h₁,h₂⟩ := B.bound _ _ hi
  obtain ⟨h₃,h₄⟩ := B.bound _ _ hj
  refine ⟨?_,by linarith,by linarith,?_⟩
  · unfold Near
    rw [Rat.cast_sub]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  apply (Nat.le_of_dvd (Nat.mul_pos (B.r i k).den_pos (B.r j k).den_pos)
    (Rat.sub_den_dvd ..)).trans
  exact (Nat.mul_le_mul (B.small _ _ hi) (B.small _ _ hj)).trans_eq (pow_add t 64 64).symm

lemma inject (T : Finset ℕ) (i j : ℕ) : Set.InjOn (B.r i) (B.shared T i j) := by
  intro k hk l hl he
  obtain ⟨ha,hb⟩ := B.location i k (mem_filter.mp hk).2.1
  obtain ⟨hc,hd⟩ := B.location i l (mem_filter.mp hl).2.1
  rw [he] at ha hb
  have h₁ : k < l+1 := by exact_mod_cast (show (k:ℝ) < l+1 by linarith)
  have h₂ : l < k+1 := by exact_mod_cast (show (l:ℝ) < k+1 by linarith)
  omega

lemma dot_bound (hm : 2*t^256 ≤ m) (ht : 0 < t) (hc : Arithmetic C)
    (T : Finset ℕ) (i j : ℕ) (hn : B.dot T i j ≠ 0) :
    ∃ v : ℚ, Near m i j v ∧ -4 ≤ v ∧ v ≤ 4 ∧ v.den ≤ t^128 ∧
      B.dot T i j ≤ 5*(C*t)^2 / v.den := by
  have he : B.dot T i j = ∑ k ∈ B.shared T i j,
      1/((B.r i k).den:ℝ) * (1/(B.r j k).den) := by
    rw [dot,shared,sum_filter]
    apply sum_congr rfl
    intro k _
    unfold val
    split_ifs <;> simp_all
  have hn' : (B.shared T i j).Nonempty := by
    by_contra h
    rw [he,not_nonempty_iff_eq_empty.mp h,sum_empty] at hn
    exact hn rfl
  obtain ⟨k,hk⟩ := hn'
  obtain ⟨hi,hj⟩ := (mem_filter.mp hk).2
  obtain ⟨hv,h₁,h₂,h₃⟩ := B.location_diff hi hj
  refine ⟨_,hv,h₁,h₂,h₃,?_⟩
  rw [he]
  apply difference_cost hc ht (B.inject T i j)
  intro l hl
  obtain ⟨hi',hj'⟩ := (mem_filter.mp hl).2
  obtain ⟨ha,hb⟩ := B.bound _ _ hi'
  obtain ⟨hw,_,_,h₄⟩ := B.location_diff hi' hj'
  exact ⟨ha,hb,near_unique hm ht hw hv h₄ h₃,B.small _ _ hi',B.small _ _ hj'⟩

lemma squares (hm : 2*t^256 ≤ m) (ht : 0 < t) (hc : Arithmetic C)
    (T : Finset ℕ) (i : ℕ) :
    (∑ j ∈ T, B.dot T i j ^ 2) ≤ 450*(C*t)^5 := by
  let J := T.filter (fun j => B.dot T i j ≠ 0)
  have he : (∑ j ∈ T, B.dot T i j ^ 2) = ∑ j ∈ J, B.dot T i j ^ 2 := by
    rw [show J = _ from rfl,sum_filter]
    apply sum_congr rfl
    intro j _
    split <;> simp_all
  have h : ∀ j ∈ J, ∃ v : ℚ, Near m i j v ∧ -4 ≤ v ∧ v ≤ 4 ∧ v.den ≤ t^128 ∧
      B.dot T i j ≤ 5*(C*t)^2 / v.den :=
    fun j hj => B.dot_bound hm ht hc _ _ _ (mem_filter.mp hj).2
  choose! v hv using h
  have hd : ∀ j ∈ J, (v j).den ∈ Icc 1 (t^128) :=
    fun j hj => mem_Icc.mpr ⟨(v j).den_pos,(hv j hj).2.2.2.1⟩
  rw [he,←sum_fiberwise_of_maps_to hd]
  have hC := hc.pos
  calc
    _ ≤ ∑ d ∈ Icc 1 (t^128), 450*(C*t)^4*(1/d) := by
      apply sum_le_sum
      intro d hd
      have hd' : 0 < d := (mem_Icc.mp hd).1
      let U := J.filter (fun j => (v j).den = d)
      have hcard : U.card ≤ 18*d := by
        apply near_card (v:=v) (m:=m) (i:=i) hd'
        intro j hj
        obtain ⟨hj,he⟩ := mem_filter.mp hj
        obtain ⟨h₁,h₂,h₃,_⟩ := hv j hj
        exact ⟨h₁,h₂,h₃,he⟩
      calc
        _ ≤ ∑ _ ∈ U, (5*(C*t)^2/(d:ℝ))^2 := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hj,he⟩ := mem_filter.mp hj
          rw [←he]
          exact pow_le_pow_left₀ (B.dot_nn T i j) (hv j hj).2.2.2.2 2
        _ ≤ 18*(d:ℝ) * (5*(C*t)^2/(d:ℝ))^2 := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
        _ = _ := by field_simp; ring
    _ ≤ _ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (hc.harmonic ht) (by positivity)).trans_eq (by ring)

def weight (T : Finset ℕ) := ∑ i ∈ T, ∑ j ∈ T, B.val i j

lemma weight_nn (T : Finset ℕ) : 0 ≤ B.weight T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => B.val_nn ..

lemma fourth (hm : 2*t^256 ≤ m) (ht : 0 < t) (hc : Arithmetic C) (T : Finset ℕ) :
    B.weight T ^ 4 ≤ (T.card:ℝ)^5 * (450*(C*t)^5) := by
  have hC := hc.pos
  let sumRow := fun i => ∑ j ∈ T, B.dot T i j
  have h₁ : B.weight T ^ 2 ≤ (T.card:ℝ) * ∑ i ∈ T, sumRow i := by
    have he : (∑ j ∈ T, (∑ i ∈ T, B.val i j)^2) = ∑ i ∈ T, sumRow i := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      rfl
    rw [weight,sum_comm,←he]
    exact sq_sum_le_card_mul_sum_sq
  have h₂ : (∑ i ∈ T, sumRow i)^2 ≤ (T.card:ℝ)^3 * (450*(C*t)^5) := by
    apply (sq_sum_le_card_mul_sum_sq (s:=T) (f:=sumRow)).trans
    calc
      _ ≤ (T.card:ℝ) * ∑ _ ∈ T, (T.card:ℝ) * (450*(C*t)^5) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro i _
        exact sq_sum_le_card_mul_sum_sq.trans
          (mul_le_mul_of_nonneg_left (B.squares hm ht hc T i) (by positivity))
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  rw [show 4 = 2*2 by decide, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring)

end Strip
end
end Goldbach.Triple
