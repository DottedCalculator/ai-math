import Analytic.Triple.Smoothing
import Analytic.Triple.Restriction

/-! # A common set of shifts preserving the large Fourier coefficients -/
namespace Goldbach.Triple
open Finset Real _root_.Goldbach.Fourier
noncomputable section

def angle (m i x : ℕ) := (↑((i*x)%m:ℕ):ℝ)/m
def box (m J i x : ℕ) := ⌊J * angle m i x⌋₊

variable {m i J a b v : ℕ} {B I : Finset ℕ}

lemma angle_range (hm : 0 < m) (i x : ℕ) :
    0 ≤ angle m i x ∧ angle m i x < 1 := by
  rw [angle]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt _ hm)⟩

lemma angle_eq (hm : 0 < m) (i x : ℕ) :
    wave ((i:ℝ)/m) x = e (angle m i x) := by
  have hh := grid_wave hm (Nat.mod_modEq (i*x) m) 1
  simp only [wave,Nat.cast_mul,Nat.cast_one] at hh
  rw [angle,wave,show (i:ℝ)/m*x = 1/m*(i*x) by ring,←hh]
  congr 1; ring

lemma box_lt (hm : 0 < m) (hJ : 0 < J) (i x : ℕ) : box m J i x < J := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  exact (Nat.floor_lt (mul_nonneg hj.le (angle_range hm i x).1)).mpr
    (mul_lt_of_lt_one_right hj (angle_range hm i x).2)

lemma close_phases (hm : 0 < m) (hJ : 0 < J) (h : box m J i a = box m J i b) :
    ‖wave ((i:ℝ)/m) a - wave ((i:ℝ)/m) b‖ ≤ 8 / J := by
  have hh (x y : ℕ) (he : box m J i x = box m J i y) :
      angle m i x - angle m i y ≤ 1/(J:ℝ) := by
    have hlo := Nat.floor_le (show 0 ≤ (J:ℝ)*angle m i y from
      mul_nonneg (by positivity) (angle_range hm _ _).1)
    unfold box at he
    rw [←he] at hlo
    rw [le_div_iff₀ (by positivity)]
    linarith [Nat.lt_floor_add_one ((J:ℝ)*angle m i x)]
  have hdist : |angle m i a-angle m i b| ≤ 1/(J:ℝ) :=
    abs_sub_le_iff.mpr ⟨hh a b h,hh b a h.symm⟩
  rw [angle_eq hm,angle_eq hm]
  let α := angle m i a
  let β := angle m i b
  have he : e α - e β = (e (α-β)-1)*e β := by
    rw [sub_mul,one_mul,←e_add,sub_add_cancel]
  rw [he,norm_mul,norm_e,mul_one]
  exact (e_near _).trans ((mul_le_mul_of_nonneg_left hdist (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (by ring))

lemma damp_loss (hm : 0 < m) (hJ : 16 ≤ J) (hb : 0 < B.card)
    (he : ∀ a ∈ B, ∀ b ∈ B, box m J i a = box m J i b) :
    1 - damp m B i ^ 3 ≤ 48 / J := by
  obtain ⟨a,ha⟩ := card_pos.mp hb
  have hJ0 : 0 < J := by omega
  have hj : (16:ℝ) ≤ J := by exact_mod_cast hJ
  have h8 : 0 ≤ 1 - 8/(J:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hdist : ‖phasor m B i - (B.card:ℂ)*wave ((i:ℝ)/m) a‖ ≤
      B.card * (8/(J:ℝ)) := by
    rw [phasor,←nsmul_eq_mul,←sum_const,←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
    exact norm_sum_le_of_le _ (fun b h => close_phases hm hJ0 (he b h a ha))
  have hph : B.card * (1 - 8/(J:ℝ)) ≤ ‖phasor m B i‖ := by
    have hh := norm_le_norm_sub_add ((B.card:ℂ)*wave ((i:ℝ)/m) a) (phasor m B i)
    rw [norm_mul,Complex.norm_natCast,wave,norm_e,mul_one,norm_sub_rev] at hh
    rw [wave] at hdist
    linarith
  have hd : (1 - 8/(J:ℝ))^2 ≤ damp m B i := by
    rw [damp,le_div_iff₀ (by positivity),mul_comm,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hph 2
  have hd' : 1 - damp m B i ≤ 16/(J:ℝ) := by
    rw [show 16/(J:ℝ) = 2*(8/J) by ring]
    linarith [sq_nonneg (8/(J:ℝ))]
  have h₁ := damp_nn m i B
  have h₂ := damp_le m i B
  have hh : 1+damp m B i+damp m B i^2 ≤ 3 := by nlinarith
  have hu := mul_le_mul hd' hh (by positivity) (by positivity)
  rw [show 48/(J:ℝ) = 16/J*3 by ring]
  linarith only [hu]

def widthCost (J F : ℕ) : ℝ := 32 * (J:ℝ)^F

lemma shifts (hv : 0 < v) (hJ : 16 ≤ J) {F : ℕ} (hI : I.card ≤ F) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 v ∧ 0 < B.card ∧
      ((32*v:ℕ):ℝ) / B.card ≤ widthCost J F ∧
      ∀ i ∈ I, 1 - damp (32*v) B i ^ 3 ≤ 48/J := by
  classical
  let m := 32*v
  have hm : 0 < m := by unfold m; positivity
  have hj : 0 < J := by omega
  let K := Icc 1 v
  let classes := Fintype.piFinset (fun _ : I => range J)
  let f := fun (x : ℕ) (i : I) => box m J i.val x
  have hc : classes.card = J^I.card := by
    simp [classes,Fintype.card_piFinset]
  have maps (x : ℕ) (_ : x ∈ K) : f x ∈ classes :=
    Fintype.mem_piFinset.mpr fun i => mem_range.mpr (box_lt hm hj _ _)
  obtain ⟨c,_,hmax⟩ := exists_max_image classes
    (fun c => (K.filter (fun x => f x = c)).card)
    (card_pos.mp (by rw [hc]; positivity))
  let B := K.filter (fun x => f x = c)
  have hcard : v ≤ J^F * B.card := by
    have he := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at he
    calc
      v = K.card := by simp [K,Nat.card_Icc]
      _ = _ := he.symm
      _ ≤ ∑ _ ∈ classes, B.card := sum_le_sum hmax
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,hc]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hj hI)
  have hb : 0 < B.card := Nat.pos_of_mul_pos_left (hv.trans_le hcard)
  refine ⟨B,filter_subset ..,hb,?_,?_⟩
  · rw [widthCost,div_le_iff₀ (by positivity)]
    exact_mod_cast (show 32*v ≤ 32*J^F * B.card by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hcard)
  intro i hi
  apply damp_loss hm hJ hb
  intro a ha b hb
  exact congrFun ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) (⟨i,hi⟩ : I)

end
end Goldbach.Triple
