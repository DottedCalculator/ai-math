import Goldbach.Weights.Perturbation

/-! # Summing local errors by the union of the two supports -/
namespace Goldbach.Weights
open Finset
noncomputable section

lemma by_union (U : Flags) (G : Flags → Flags → ℝ) (f : Flags → ℝ)
    (h0 : ∀ A ⊆ U, 0 ≤ f A) (h : ∀ A ⊆ U, ∀ B ⊆ U, G A B ≤ f (A ∪ B)) :
    (∑ A ∈ U.powerset, ∑ B ∈ U.powerset, G A B) ≤ ∑ V ∈ U.powerset, 4^V.card * f V := by
  let F := fun p : Flags × Flags => p.1 ∪ p.2
  have hm : ∀ p ∈ U.powerset ×ˢ U.powerset, F p ∈ U.powerset := by
    rintro ⟨A,B⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb))
  rw [←sum_product', ←sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro V hv
  let S := (U.powerset ×ˢ U.powerset).filter fun p => F p = V
  have hsub : S ⊆ V.powerset ×ˢ V.powerset := by
    rintro ⟨A,B⟩ hp
    have he : A ∪ B = V := (mem_filter.mp hp).2
    rw [←he]
    exact mem_product.mpr ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩
  have hcard : (S.card:ℝ) ≤ 4^V.card := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans_eq
    rw [card_product,card_powerset]
    push_cast
    rw [←mul_pow]; norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard (h0 _ (mem_powerset.mp hv)))
  rw [← nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  rintro ⟨A,B⟩ hp
  obtain ⟨hmem,he⟩ := mem_filter.mp hp
  have hx := mem_product.mp hmem
  rw [← he]
  exact h _ (mem_powerset.mp hx.1) _ (mem_powerset.mp hx.2)

lemma by_card (U : Flags) (G : Flags → Flags → ℝ) (f : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ f n) (h : ∀ A ⊆ U, ∀ B ⊆ U, G A B ≤ f (A ∪ B).card) :
    (∑ A ∈ U.powerset, ∑ B ∈ U.powerset, G A B) ≤
      ∑ V ∈ U.powerset, 4^V.card * f V.card :=
  by_union U G (fun a => f a.card) (fun _ _ => h0 _) h

lemma powerset_moment (U : Flags) {t : ℝ} (ht : 0 ≤ t) :
    ∑ V ∈ U.powerset, t^V.card ≤ Real.exp (U.card * t) := by
  have h := (Real.add_one_le_exp t)
  rw [←show (∏ _ ∈ U, (1+t)) = ∑ V ∈ U.powerset, t^V.card by
    simpa using (prod_one_add (f:=fun _ => t) U)]
  rw [prod_const,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

lemma powerset_zero (U : Flags) (x : ℝ) :
    (∑ V ∈ U.powerset, if V.card = 0 then x else 0) = x := by
  simp [card_eq_zero]

lemma powerset_one (U : Flags) (x : ℝ) :
    (∑ V ∈ U.powerset, if V.card = 1 then x else 0) = U.card * x := by
  rw [←sum_filter]
  have he : U.powerset.filter (fun V => V.card = 1) = U.powersetCard 1 := by ext; simp
  rw [he,sum_const,card_powersetCard,Nat.choose_one_right,nsmul_eq_mul]

lemma powerset_tail (U : Flags) {t : ℝ} (ht : 0 ≤ t) (hu : U.card * t ≤ 1) :
    ∑ V ∈ U.powerset, (if 2 ≤ V.card then t^V.card else 0) ≤ (U.card * t)^2 := by
  have he : ∑ V ∈ U.powerset, (if 2 ≤ V.card then t^V.card else 0) =
      (∑ V ∈ U.powerset, t^V.card) - 1 - U.card*t := by
    conv_rhs =>
      rw [← powerset_one U t,← powerset_zero U 1,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro V _
    rcases Nat.eq_zero_or_pos V.card with hz|hz
    · simp [hz]
    by_cases h : V.card = 1
    · simp [h]
    simp [show 2 ≤ V.card by omega,h,hz.ne']
  rw [he]
  have h := Real.abs_exp_sub_one_sub_id_le (x:=U.card*t) (by rwa [abs_of_nonneg (by positivity)])
  linarith only [powerset_moment U ht,(abs_le.mp h).2]

lemma principal_norm (U : Flags) {t : ℝ} (ht : 0 ≤ t) (hs : (U.card:ℝ)*(4*t) ≤ 1)
    (G : Flags → Flags → ℂ)
    (h₀ : G ∅ ∅ = 0)
    (h₁ : ∀ A ⊆ U, ∀ B ⊆ U, (A ∪ B).card = 1 → ‖G A B‖ ≤ t^2)
    (h₂ : ∀ A ⊆ U, ∀ B ⊆ U, ‖G A B‖ ≤ (U.card + 2:ℝ) * t^(A ∪ B).card) :
    (∑ A ∈ U.powerset, ∑ B ∈ U.powerset, ‖G A B‖) ≤
      20 * (U.card + 2:ℝ)^3 * t^2 := by
  let f := fun n : ℕ => if n = 1 then t^2 else if 2 ≤ n then (U.card+2:ℝ)*t^n else 0
  apply le_trans (by_card U (fun A B => ‖G A B‖) f
    (fun _ => by unfold f; split_ifs <;> positivity) ?_)
  · have he : ∀ V : Flags, 4^V.card * f V.card =
        (if V.card = 1 then 4*t^2 else 0) +
        (U.card+2:ℝ) * (if 2 ≤ V.card then (4*t)^V.card else 0) := by
      intro V
      by_cases h : V.card = 1
      · simp [f,h]
      by_cases hv : 2 ≤ V.card <;> simp [f,h,hv,mul_pow]; ring
    simp_rw [he]
    rw [sum_add_distrib,powerset_one,←mul_sum]
    apply (add_le_add_right (mul_le_mul_of_nonneg_left
      (powerset_tail U (by positivity) hs) (by positivity : 0 ≤ (U.card+2:ℝ))) _).trans
    have hcard : 0 ≤ (U.card:ℝ) := by positivity
    ring_nf
    first | positivity | (apply sub_nonneg.mp; ring_nf; positivity)
  intro A hA B hB
  unfold f
  split
  · next hh => exact h₁ _ hA _ hB hh
  split
  · exact h₂ _ hA _ hB
  next hn hm =>
    have hz : (A ∪ B).card = 0 := by omega
    obtain ⟨rfl,rfl⟩ := union_eq_empty.mp (card_eq_zero.mp hz)
    simp [h₀]

end

lemma twisted_norm (U : Flags) {t : ℝ} (ht : 0 ≤ t) (hs : (U.card:ℝ)*(4*t) ≤ 1)
    (G : Flags → Flags → ℂ)
    (h₀ : ‖G ∅ ∅‖ ≤ t)
    (h₂ : ∀ A ⊆ U, ∀ B ⊆ U, ‖G A B‖ ≤ (U.card + 2:ℝ) * t^(A ∪ B).card) :
    (∑ A ∈ U.powerset, ∑ B ∈ U.powerset, ‖G A B‖) ≤
      9 * (U.card + 2:ℝ)^2 * t := by
  let f := fun n : ℕ => if n = 0 then t else (U.card+2:ℝ)*t^n
  apply le_trans (by_card U (fun A B => ‖G A B‖) f
    (fun _ => by unfold f; split <;> positivity) ?_)
  · have he : ∀ V : Flags, 4^V.card * f V.card =
        (if V.card = 0 then t else 0) + (U.card+2:ℝ) *
        ((4*t)^V.card - if V.card = 0 then 1 else 0) := by
      intro V
      by_cases h : V.card = 0
      · simp [f,h]
      simp [f,h,mul_pow]; ring
    simp_rw [he]
    rw [sum_add_distrib,powerset_zero,←mul_sum,sum_sub_distrib,powerset_zero]
    have hb : (∑ V ∈ U.powerset, (4*t)^V.card) - 1 ≤ 2 * (U.card*(4*t)) := by
      have h := Real.abs_exp_sub_one_sub_id_le (x:=U.card*(4*t))
        (by rwa [abs_of_nonneg (by positivity)])
      have hsq := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (U.card:ℝ)*(4*t))
      linarith only [powerset_moment U (show 0 ≤ 4*t by positivity),(abs_le.mp h).2,hsq]
    apply (add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (U.card+2:ℝ))) _).trans
    apply sub_nonneg.mp
    ring_nf; positivity
  intro A hA B hB
  unfold f
  split
  · next hz =>
    obtain ⟨rfl,rfl⟩ := union_eq_empty.mp (card_eq_zero.mp hz)
    exact h₀
  exact h₂ _ hA _ hB

end Goldbach.Weights
