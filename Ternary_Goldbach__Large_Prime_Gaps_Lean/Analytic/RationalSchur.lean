import Goldbach.Rational
import OAI.NumberTheory.Ostmann.Arithmetic.DivisorGrowth

/-!
# Schur row bound on rational frequencies

A denominator estimate with exponent 4/5 suffices for the two-row
application. The wave is scaled by d^(-1/4) and the Schur weight is 1/d.
No squarefreeness hypothesis is needed for the matrix norm bound.
-/
namespace Goldbach.Rational
open Finset Real
noncomputable section

def entry (r s : ℚ) := (s.den:ℝ)^(-(5/4:ℝ)) * ((r-s).den:ℝ)^(-(4/5:ℝ))

lemma single_cost (e h M b : ℝ) (he : 0 < e) (hh : 0 < h) (hM : 0 < M)
    (hb : 0 < b) (hbe : b ≤ e) (hhM : h ≤ M) :
    (e*h/M) * (e^(-(5/4:ℝ)) * h^(-(4/5:ℝ))) ≤
      b^(-(1/4:ℝ)) * M^(-(4/5:ℝ)) := by
  calc
    _ = (e^(-(1/4:ℝ)) * h^(1/5:ℝ)) / M := by
      rw [show -(1/4:ℝ) = 1 + -(5/4:ℝ) by norm_num, Real.rpow_add he,Real.rpow_one,
        show (1/5:ℝ) = 1 + -(4/5:ℝ) by norm_num, Real.rpow_add hh,Real.rpow_one]
      ring
    _ ≤ (b^(-(1/4:ℝ)) * M^(1/5:ℝ)) / M :=
      div_le_div_of_nonneg_right (mul_le_mul (rpow_le_rpow_of_nonpos hb hbe (by norm_num))
        (rpow_le_rpow hh.le hhM (by norm_num)) (by positivity) (by positivity)) hM.le
    _ = _ := by
      rw [show -(4/5:ℝ) = 1/5-1 by norm_num,rpow_sub_one hM.ne']
      ring

variable {r : ℚ} {b e h : ℕ} {T : Finset ℚ}

lemma fiber_cost (hT : ∀ s ∈ T, s ∈ Set.Ico (0:ℚ) 1 ∧ level r s = b ∧
    s.den = e ∧ (r-s).den = h) :
    ∑ s ∈ T, entry r s ≤ (b:ℝ)^(-(1/4:ℝ)) * ((r.den*b:ℕ):ℝ)^(-(4/5:ℝ)) := by
  rcases T.eq_empty_or_nonempty with ht | ⟨s,hs⟩
  · rw [ht,sum_empty]; positivity
  obtain ⟨_,rfl,rfl,rfl⟩ := hT s hs
  have hcard := fiber_card r s.den_pos T (e:=s.den) (h:=(r-s).den)
    (fun t ht => ⟨(hT _ ht).1,(hT _ ht).2.2⟩)
  have he : 0 < (s.den:ℝ) := by exact_mod_cast s.den_pos
  have hh : 0 < ((r-s).den:ℝ) := by exact_mod_cast (r-s).den_pos
  have hb : 0 < (level r s:ℝ) := by exact_mod_cast level_pos r s
  have hM := Nat.lcm_pos r.den_pos s.den_pos
  have hM' : 0 < (Nat.lcm r.den s.den:ℝ) := by exact_mod_cast hM
  rw [level_mul]
  have hG : (Nat.gcd s.den (r-s).den:ℝ) =
      (s.den:ℝ)*(r-s).den / (Nat.lcm r.den s.den:ℝ) := by
    rw [eq_div_iff hM'.ne']
    exact_mod_cast (show Nat.gcd s.den (r-s).den * Nat.lcm r.den s.den =
      s.den * (r-s).den by rw [← common_lcm, Nat.gcd_mul_lcm])
  calc
    _ = (T.card:ℝ) * ((s.den:ℝ)^(-(5/4:ℝ))*((r-s).den:ℝ)^(-(4/5:ℝ))) := by
      rw [←nsmul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro i hi
      rw [entry,(hT _ hi).2.2.1,(hT _ hi).2.2.2]
    _ ≤ (Nat.gcd s.den (r-s).den:ℝ) *
        ((s.den:ℝ)^(-(5/4:ℝ))*((r-s).den:ℝ)^(-(4/5:ℝ))) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ ≤ _ := by
      rw [hG]
      exact single_cost _ _ _ _ he hh hM' hb (by exact_mod_cast level_le r s)
        (by exact_mod_cast Nat.le_of_dvd hM (Rat.sub_den_dvd_lcm r s))

lemma level_cost (hb : 0 < b) (hT : ∀ s ∈ T, s ∈ Set.Ico (0:ℚ) 1 ∧ level r s = b) :
    ∑ s ∈ T, entry r s ≤ ((r.den*b).divisors.card:ℝ)^2 *
      ((b:ℝ)^(-(1/4:ℝ)) * ((r.den*b:ℕ):ℝ)^(-(4/5:ℝ))) := by
  let M := r.den * b
  let U := M.divisors ×ˢ M.divisors
  let val := fun s : ℚ => (s.den, (r-s).den)
  have hM : M ≠ 0 := (Nat.mul_pos r.den_pos hb).ne'
  have map : ∀ s ∈ T, val s ∈ U := by
    intro s hs
    have he : M = Nat.lcm r.den s.den := by unfold M; rw [←(hT _ hs).2,level_mul]
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he.symm ▸ Nat.dvd_lcm_right ..,hM⟩,
      Nat.mem_divisors.mpr ⟨he.symm ▸ Rat.sub_den_dvd_lcm r s,hM⟩⟩
  rw [←sum_fiberwise_of_maps_to map]
  have hcard : (U.card:ℝ) = ((r.den*b).divisors.card:ℝ)^2 := by
    rw [card_product,Nat.cast_mul,sq]
  rw [←hcard,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro q _
  apply fiber_cost (e:=q.1) (h:=q.2)
  intro s hs
  obtain ⟨hs,hval⟩ := mem_filter.mp hs
  exact ⟨(hT _ hs).1,(hT _ hs).2,congrArg Prod.fst hval,congrArg Prod.snd hval⟩

lemma level_power {d b : ℝ} (hd : 1 ≤ d) (hb : 0 < b) :
    (d*b)^(1/40:ℝ) * (b^(-(1/4:ℝ)) * (d*b)^(-(4/5:ℝ))) ≤
      d^(-(3/4:ℝ)) * b^(-(41/40:ℝ)) := by
  have hd0 : 0 < d := by linarith
  rw [Real.mul_rpow hd0.le hb.le,Real.mul_rpow hd0.le hb.le]
  calc
    _ = d^((1/40:ℝ)+ -(4/5:ℝ)) * b^((1/40:ℝ)+ -(1/4:ℝ)+ -(4/5:ℝ)) := by
      rw [rpow_add hd0,rpow_add hb,rpow_add hb]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1/40:ℝ) + -(4/5) ≤ -(3/4))) _
        |>.trans_eq
      · norm_num
      · positivity

theorem row_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℚ) (I : Finset ℚ), (∀ s ∈ I, s ∈ Set.Ico (0:ℚ) 1) →
      ∑ s ∈ I, entry r s ≤ C * (r.den:ℝ)^(-(3/4:ℝ)) := by
  obtain ⟨A,hA,hd⟩ := OAI.Ostmann.Arithmetic.divisors_card_pow_le_rpow
    2 (1/40) (by norm_num)
  let f := fun b : ℕ => (b:ℝ)^(-(41/40:ℝ))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hn : ∀ b, 0 ≤ f b := by intro b; unfold f; positivity
  refine ⟨A * (1 + ∑' b, f b),mul_pos hA (add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hn)),?_⟩
  intro r I hi
  let U := I.image (level r)
  have hm : ∀ s ∈ I, level r s ∈ U := fun s hs => mem_image_of_mem _ hs
  have hr : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [←sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ b ∈ U, A * (r.den:ℝ)^(-(3/4:ℝ)) * f b := by
      apply sum_le_sum
      intro b hb
      have hb' : 0 < b := by obtain ⟨s,_,rfl⟩ := mem_image.mp hb; exact level_pos r s
      have hT : ∀ s ∈ I.filter (fun s => level r s = b),
          s ∈ Set.Ico (0:ℚ) 1 ∧ level r s = b := fun _ hs =>
        ⟨hi _ (mem_filter.mp hs).1,(mem_filter.mp hs).2⟩
      apply (level_cost hb' hT).trans
      apply (mul_le_mul_of_nonneg_right (hd _ (Nat.mul_pos r.den_pos hb')) (by positivity)).trans
      rw [mul_assoc, Nat.cast_mul, mul_assoc A]
      exact mul_le_mul_of_nonneg_left (level_power hr (by positivity)) hA.le
    _ ≤ _ := by
      rw [←mul_sum,mul_right_comm A]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        ((hf.sum_le_tsum U (fun i _ => hn i)).trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

end
end Goldbach.Rational
