import Goldbach.FiniteCover
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Chebyshev

/-! # Bounding the free-divisor exceptions in the translation argument -/
namespace Goldbach.Translation
open Finset Real
noncomputable section

variable {D Y z u : ℕ} {L : ℝ}

/-- Positions made exceptional by the supplemental modulus. -/
def pinned (Y D z : ℕ) : Finset ℕ :=
  (D.primeFactors.filter (fun p => z < p)).biUnion
    (fun p => (Icc 1 (Y/p)).image (fun n => n*p))

def large (Y u : ℕ) : Finset ℕ :=
  (Icc 1 (Y/u)).biUnion
    (fun m => (Y/m).primesLE.image (fun p => p*m))

open scoped Classical in
noncomputable def smooth (Y z : ℕ) :=
  (Icc 1 Y).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ z

theorem classify (hD : 0 < D) (hu : 0 < u) :
    exceptional D z u ⊆ smooth (6*D) z ∪ pinned (6*D) D z ∪ large (6*D) u := by
  classical
  intro j hj
  obtain ⟨h,hfree⟩ := mem_filter.mp hj
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ j → p ≤ z
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hs⟩))
  push Not at hs
  obtain ⟨p,hp,hpj,hpz⟩ := hs
  obtain ⟨hj0,hjY⟩ := mem_Icc.mp h
  have hm := Nat.div_pos (Nat.le_of_dvd hj0 hpj) hp.pos
  have he := Nat.div_mul_cancel hpj
  by_cases hpu : p ≤ u
  · have hh : p ∣ D := by
      by_contra hn
      exact hfree ⟨p,hp,hpz,hpu,hn,hpj⟩
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hh,hD.ne'⟩,hpz⟩,
      mem_image.mpr ⟨j/p,mem_Icc.mpr ⟨hm,?_⟩,he⟩⟩))
    exact (Nat.le_div_iff_mul_le hp.pos).mpr (he.trans_le hjY)
  refine mem_union_right _ (mem_biUnion.mpr ⟨j/p,mem_Icc.mpr ⟨hm,?_⟩,
    mem_image.mpr ⟨p,Nat.mem_primesLE.mpr ⟨?_,hp⟩,by rwa [mul_comm]⟩⟩)
  · exact (Nat.le_div_iff_mul_le hu).mpr
      ((Nat.mul_le_mul_left _ (le_of_not_ge hpu)).trans (he.trans_le hjY))
  rw [Nat.le_div_iff_mul_le hm,mul_comm,he]
  exact hjY

lemma factor_count (hd : 0 < D) : (D.primeFactors.card:ℝ) ≤ 2 * log D := by
  have hc : (2:ℕ)^D.primeFactors.card ≤ D := by
    rw [← prod_const (s:=D.primeFactors)]
    exact (prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd D))
  have hh : (2:ℝ)^D.primeFactors.card ≤ D := by exact_mod_cast hc
  have he := log_le_log (by positivity) hh
  rw [Real.log_pow] at he
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h2
  nlinarith [Nat.cast_nonneg (α:=ℝ) D.primeFactors.card]

lemma pinned_bound (Y : ℕ) (hd : 0 < D) (hz : 0 < z) :
    ((pinned Y D z).card:ℝ) ≤ 2 * log D * (Y / (z:ℝ)) := by
  unfold pinned
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ D.primeFactors.filter (fun p => z < p), (Y:ℝ) / z := by
      apply sum_le_sum
      intro p hp
      have hh := (mem_filter.mp hp).2
      apply (Nat.cast_le.mpr card_image_le).trans
      rw [Nat.card_Icc,Nat.add_sub_cancel]
      exact (Nat.cast_div_le (α:=ℝ)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hh.le))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le ..)).trans
        (factor_count hd)) (by positivity)

/-- No uniqueness of the large prime factor is needed. -/
lemma large_bound (hL : 0 < L) (hu : 0 < u)
    (hlog : L/2 ≤ log u)
    (hπ : ∀ n : ℕ, u ≤ n → (n.primeCounting:ℝ) ≤ 4*n / log n) :
    ((large Y u).card:ℝ) ≤ (8*Y/L) * (1 + log (↑(Y/u):ℝ)) := by
  unfold large
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  have huv : 0 < (u:ℝ) := by positivity
  calc
    _ ≤ ∑ m ∈ Icc 1 (Y/u), (8*Y/L) * (m:ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hm,hmu⟩ := mem_Icc.mp hm
      have hmy : u ≤ Y/m := by
        rw [Nat.le_div_iff_mul_le hm,mul_comm]
        exact (Nat.le_div_iff_mul_le hu).mp hmu
      have hlog' := hlog.trans (Real.log_le_log huv (Nat.cast_le.mpr hmy))
      apply (Nat.cast_le.mpr card_image_le).trans
      rw [Nat.primesLE_card_eq_primeCounting]
      refine (hπ _ hmy).trans ?_
      calc
        _ ≤ (4*((Y:ℝ)/m))/(L/2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num))
            (by positivity) hlog'
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log (Y/u)

theorem exceptional_bound (hD : 0 < D) (hu : 0 < u) (hz : 0 < z)
    (hL : 2 ≤ L) (hLL : 1 ≤ log L)
    (hlog : L/2 ≤ log u) (hDlog : log D ≤ 2*L)
    (hzL : L^2 ≤ (z:ℝ)) (hquot : log (↑(6*D/u):ℝ) ≤ 5*log L)
    (hπ : ∀ n : ℕ, u ≤ n → (n.primeCounting:ℝ) ≤ 4*n / log n)
    (hs : ((smooth (6*D) z).card:ℝ) ≤ ((6*D:ℕ):ℝ)/L^3) :
    ((exceptional D z u).card:ℝ) ≤ 320 * D * log L / L := by
  have hL0 : 0 < L := by linarith
  have hd : 0 < (D:ℝ) := by positivity
  have hc := (card_le_card (classify (z:=z) hD hu)).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_add,Nat.cast_add]
  apply (add_le_add (add_le_add hs (pinned_bound _ hD hz)) (large_bound hL0 hu hlog hπ)).trans
  push_cast
  have h₁ : 6 * (D:ℝ) / L^3 ≤ 6 * D / L :=
    div_le_div_of_nonneg_left (by positivity) hL0 (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ L by linarith) (show 1 ≤ (3:ℕ) by decide))
  have h₂ : 2*log D * (6*D/(z:ℝ)) ≤ 24*D/L := by
    calc
      _ ≤ 2*(2*L)*(6*D/L^2) := by gcongr
      _ = _ := by field_simp; ring
  have h₃ : 8*(6*D:ℝ)/L * (1 + log (↑(6*D/u):ℝ)) ≤
      8*(6*D:ℝ)/L * (6*log L) := by gcongr; linarith
  have h₄ := mul_le_mul_of_nonneg_left hLL (show 0 ≤ (D:ℝ)/L by positivity)
  have h₅ : 0 ≤ (D:ℝ)/L := by positivity
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅]

end
end Goldbach.Translation
