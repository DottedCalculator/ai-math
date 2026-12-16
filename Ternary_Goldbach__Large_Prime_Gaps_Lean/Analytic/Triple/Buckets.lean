import Analytic.Triple.Strip

/-! # Summing strips and counting large coefficients -/
namespace Goldbach.Triple
open Real Finset
noncomputable section

abbrev Bucket := ℕ × Bool
def buckets (t : ℕ) := Icc 1 (t^64) ×ˢ (univ : Finset Bool)
def shift (b : Bucket) : ℝ := if b.2 then (b.1:ℝ)-1 else -(b.1:ℝ)
def error (m i j : ℕ) (r : ℚ) := (i:ℝ)-j-m*r
def noise (t : ℕ) := 16/(t:ℝ)^60
def rent (t : ℕ) (b : Bucket) := 16*(t:ℝ)^4 * (1/b.1)

variable {t m i j : ℕ} {x C : ℝ}

lemma bucket_cover (hx : |x| < (t:ℝ)^64) :
    ∃ b ∈ buckets t, shift b ≤ x ∧ x < shift b + 1 ∧ (b.1:ℝ) ≤ 1+|x| := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx ⊢
    have hl := Nat.floor_le h
    have hu := Nat.lt_floor_add_one x
    have ht : ⌊x⌋₊ < t^64 := by exact_mod_cast hl.trans_lt hx
    exact ⟨(⌊x⌋₊+1,true),mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,ht⟩,mem_univ _⟩,
      by simp [shift,hl],by simpa [shift] using hu,by push_cast; linarith⟩
  have hneg := lt_of_not_ge h
  rw [abs_of_neg hneg] at hx ⊢
  have hl := Nat.le_ceil (-x)
  have hu := Nat.ceil_lt_add_one (by linarith : 0 ≤ -x)
  have ht : ⌈-x⌉₊ ≤ t^64 := Nat.ceil_le.mpr (by exact_mod_cast hx.le)
  refine ⟨(⌈-x⌉₊,false),mem_product.mpr
    ⟨mem_Icc.mpr ⟨Nat.ceil_pos.mpr (by linarith),ht⟩,mem_univ _⟩,?_,?_,?_⟩
  all_goals simp only [shift,Bool.false_eq_true,↓reduceIte]; linarith

lemma rent_nn (t : ℕ) (b : Bucket) : 0 ≤ rent t b := by unfold rent; positivity

lemma rent_total (hc : Arithmetic C) (ht : 0 < t) :
    ∑ b ∈ buckets t, rent t b ≤ 32*C*t^5 := by
  have h : ∑ i ∈ Icc 1 (t^64), 1/(i:ℝ) ≤ C*t := by
    apply le_trans _ (hc.harmonic ht)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    exact Icc_subset_Icc_right (Nat.pow_le_pow_right ht (by decide))
  rw [buckets,sum_product]
  simp only [rent,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    ←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (t:ℝ)^4 by positivity)]

/-- Either a negligible tail, or a single nearby rational with a
reciprocal-denominator and geometric-series bound. -/
def Major (m t i j : ℕ) (u : ℝ) : Prop :=
  u ≤ noise t ∨ ∃ r : ℚ, -2 ≤ r ∧ r ≤ 2 ∧ r.den ≤ t^64 ∧
    |error m i j r| < (t:ℝ)^64 ∧
    u ≤ noise t + 16*(t:ℝ)^4*(1/(1+|error m i j r|))*(1/r.den)

lemma Major.locate {u : ℝ} (h : Major m t i j u) (hu : noise t < u) :
    ∃ (b : Bucket) (r : ℚ), b ∈ buckets t ∧ -2 ≤ r ∧ r ≤ 2 ∧ r.den ≤ t^64 ∧
      shift b ≤ error m i j r ∧ error m i j r < shift b+1 ∧
      u ≤ noise t + rent t b * (1/r.den) := by
  obtain ⟨r,h₁,h₂,h₃,he,hv⟩ := h.resolve_left hu.not_ge
  obtain ⟨b,hb,hl,hu',hx⟩ := bucket_cover he
  have hpos : 0 < (b.1:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_product.mp hb).1).1
  refine ⟨b,r,hb,h₁,h₂,h₃,hl,hu',hv.trans ?_⟩
  unfold rent
  gcongr

lemma sum_major (hm : 2*t^256 ≤ m) (ht : 0 < t) (hc : Arithmetic C)
    (T : Finset ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ i ∈ T, ∀ j ∈ T, Major m t i j (F i j)) :
    ∃ W : ℝ, 0 ≤ W ∧ W^4 ≤ (T.card:ℝ)^5 * (450*(C*t)^5) ∧
      (∑ i ∈ T, ∑ j ∈ T, F i j) ≤ (T.card:ℝ)^2 * noise t + 32*C*t^5*W := by
  classical
  have hl := fun i hi j hj => (hF i hi j hj).locate
  choose! b r h using hl
  let active := fun (k : Bucket) (i j : ℕ) =>
    ∃ hi : i ∈ T, ∃ hj : j ∈ T, ∃ hn : noise t < F i j, b i j = k
  let B : ∀ k : Bucket, Strip m t (shift k) :=
    fun k => {
      useAt := active k
      r := r
      small := by
        rintro i j ⟨hi,hj,hn,_⟩
        exact (h i hi j hj hn).2.2.2.1
      bound := by
        rintro i j ⟨hi,hj,hn,_⟩
        exact ⟨(h i hi j hj hn).2.1,(h i hi j hj hn).2.2.1⟩
      location := by
        rintro i j ⟨hi,hj,hn,he⟩
        rw [←he]
        exact ⟨(h i hi j hj hn).2.2.2.2.1,(h i hi j hj hn).2.2.2.2.2.1⟩ }
  have hb : (buckets t).Nonempty :=
    ⟨(1,true),mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,one_le_pow₀ ht⟩,mem_univ _⟩⟩
  obtain ⟨k,_,hk⟩ := exists_max_image (buckets t) (fun z => (B z).weight T) hb
  refine ⟨_,(B k).weight_nn T,(B k).fourth hm ht hc T,?_⟩
  have bound (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) :
      F i j ≤ noise t + ∑ z ∈ buckets t, rent t z * (B z).val i j := by
    have hnn : ∀ z ∈ buckets t, 0 ≤ rent t z * (B z).val i j :=
      fun z _ => mul_nonneg (rent_nn ..) ((B z).val_nn ..)
    by_cases hn : noise t < F i j
    · have hz := h i hi j hj hn
      apply hz.2.2.2.2.2.2.trans
      apply add_le_add le_rfl
      apply le_trans _ (single_le_sum hnn hz.1)
      rw [Strip.val,ite_eq_left (show (B (b i j)).useAt i j from ⟨hi,hj,hn,rfl⟩)]
    exact (le_of_not_gt hn).trans (le_add_of_nonneg_right (sum_nonneg hnn))
  apply (sum_le_sum (fun i hi => sum_le_sum (bound i hi))).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [←mul_assoc,←sq]
  apply add_le_add le_rfl
  have he :
      (∑ i ∈ T, ∑ j ∈ T, ∑ z ∈ buckets t, rent t z * (B z).val i j) =
        ∑ z ∈ buckets t, rent t z * (B z).weight T := by
    simp_rw [sum_comm (s:=T) (t:=buckets t)]
    simp only [Strip.weight,mul_sum]
  rw [he]
  apply le_trans (b:=∑ z ∈ buckets t, rent t z * (B k).weight T)
  · exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hk z hz) (rent_nn ..)
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (rent_total hc ht) ((B k).weight_nn T)

def budget (C : ℝ) := 10000*C^3

lemma budget_big (hc : Arithmetic C) : 1 ≤ budget C := by
  have he : (1:ℝ) ≤ C := by linarith [hc.big]
  unfold budget
  linarith [one_le_pow₀ (n:=3) he]

lemma force {u W N : ℝ} (hu : 4 ≤ u) (_hw : 0 ≤ W) (hN : 0 ≤ N) (hC : 0 < C)
    (hb : (N*(1/u^28))^2 ≤ 3 * (N^2 * (16/u^60) + 32*C*u^5*W))
    (hw' : W^4 ≤ N^5*(450*(C*u)^5)) : N ≤ budget C * u^83 := by
  have hu' : 0 < u := by linarith
  have h₁ : N^2 ≤ 192*C*u^61*W := by
    have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ u^56 by positivity)
    have he : (N*(1/u^28))^2*u^56 = N^2 := by field_simp
    have he' : 3 * (N^2 * (16/u^60) + 32*C*u^5*W) * u^56 =
        N^2 * (48/u^4) + 96*C*u^61*W := by field_simp; ring
    rw [he,he'] at h
    have hv : 48/u^4 ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hu 4]
    linarith only [h,mul_le_mul_of_nonneg_left hv (sq_nonneg N)]
  rcases eq_or_lt_of_le hN with he|hn
  · rw [←he]; unfold budget; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by unfold budget; positivity)
  apply le_of_mul_le_mul_left _ (show 0 < N^5 by positivity)
  calc
    _ = (N^2)^4 := by ring
    _ ≤ (192*C*u^61*W)^4 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = (192*C*u^61)^4 * W^4 := by rw [mul_pow]
    _ ≤ (192*C*u^61)^4 * (N^5 * (450*(C*u)^5)) := by gcongr
    _ = (192^4*450) * (N^5 * C^9 * u^249) := by ring
    _ ≤ (10000^3) * (N^5 * C^9 * u^249) := by gcongr; norm_num
    _ = _ := by unfold budget; ring

theorem cardinal (hm : 2*t^256 ≤ m) (ht : 4 ≤ t) (hc : Arithmetic C)
    (T : Finset ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ i ∈ T, ∀ j ∈ T, Major m t i j (F i j))
    (h : ((T.card:ℝ)*(1/t^28))^2 ≤ 3 * ∑ i ∈ T, ∑ j ∈ T, F i j) :
    (T.card:ℝ) ≤ budget C * t^83 := by
  obtain ⟨W,hw,h₁,h₂⟩ := sum_major hm (by omega) hc T F hF
  exact force (by exact_mod_cast ht) hw (by positivity) hc.pos
    (h.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))) h₁

end
end Goldbach.Triple
