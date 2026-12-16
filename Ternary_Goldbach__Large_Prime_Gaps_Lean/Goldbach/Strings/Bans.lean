import Goldbach.Strings.Assembly
import Goldbach.Strings.Packing
import Goldbach.Parameters
import Goldbach.Weights.Euler

/-!
# Choosing many layouts with well-separated offsets

The ambient set consists of multiples of W = B*d up to A = W*t.
After dividing by W we exclude short differences and differences with
a prime factor above the wheel cutoff. Any remaining difference has
all prime factors in the common modulus.
-/
namespace Goldbach.Strings
open Finset Weights
noncomputable section

def points (W t : ℕ) := (Icc 1 t).image (W * ·)

def forbidden (u t K : ℕ) :=
  range (t/(16*K)+1) ∪ (primeSlice u t).biUnion (fun p => (Icc 1 t).filter (p ∣ ·))

def bans (W u t K : ℕ) (i : ℕ) :=
  ((forbidden u t K).image (fun b => i+W*b)) ∪ ((forbidden u t K).image (fun b => i-W*b))

variable {u t K W d n p : ℕ} {S : Finset ℕ} {X c : ℝ}

lemma points_size (hw : 0 < W) (t : ℕ) : (points W t).card = t := by
  rw [points,card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel hw),
    Nat.card_Icc,Nat.add_sub_cancel]

lemma points_info {i : ℕ} (hw : 0 < W) (h : i ∈ points W t) :
    0 < i ∧ i ≤ W*t ∧ W ∣ i := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  exact ⟨Nat.mul_pos hw hl,Nat.mul_le_mul_left _ hu,dvd_mul_right ..⟩

lemma mult_count (hp : 0 < p) (t : ℕ) :
    ((#({i ∈ Icc 1 t | p ∣ i}):ℕ):ℝ) ≤ (t:ℝ)/p := by
  have he : (Icc 1 t).filter (p ∣ ·) ⊆ (Icc 1 (t/p)).image (p * ·) := by
    intro i hi
    obtain ⟨h,hd⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_image.mpr ⟨i/p,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) hp,
      Nat.div_le_div_right hu⟩,Nat.mul_div_cancel' hd⟩
  have hh := (card_le_card he).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact (Nat.cast_le.mpr hh).trans Nat.cast_div_le

lemma forbidden_size (hk : 0 < K) (ht : 16*K ≤ t)
    (hs : (∑ p ∈ primeSlice u t, 1/(p:ℝ)) ≤ 1/(8*K)) :
    (forbidden u t K).card * (4*K) ≤ t := by
  let Z := (primeSlice u t).biUnion (fun p => (Icc 1 t).filter (p ∣ ·))
  have hz : (Z.card:ℝ) ≤ t / (8*K:ℝ) := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply le_trans (b:=∑ p ∈ primeSlice u t, (t:ℝ)*(1/p))
    · apply sum_le_sum
      intro p hp
      rw [mul_one_div]
      exact mult_count (slice_primes _ _ _ hp).pos t
    rw [←mul_sum,←mul_one_div (t:ℝ) (8*K)]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hz' : Z.card * (8*K) ≤ t := by
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < 8*(K:ℝ))).mp hz
  have hc : (t/(16*K)+1)*(8*K) ≤ t := by
    nlinarith only [ht,Nat.div_mul_le_self t (16*K)]
  have hu : (forbidden u t K).card ≤ (t/(16*K)+1)+Z.card :=
    (card_union_le ..).trans (by rw [card_range])
  nlinarith only [hz',hc,Nat.mul_le_mul_right (4*K) hu]

lemma few (hw : 0 < W) (hk : 0 < K) (ht : 16*K ≤ t)
    (hs : (∑ p ∈ primeSlice u t, 1/(p:ℝ)) ≤ 1/(8*K)) :
    FewBans (points W t) (bans W u t K) K := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    exact mem_union_left _ (mem_image.mpr ⟨0,mem_union_left _ (mem_range.mpr (Nat.succ_pos _)),
      by simp⟩)
  · intro i hi j hj hm
    have hp := (points_info hw hj).1
    rcases mem_union.mp hm with h|h
    · obtain ⟨b,hb,he⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image.mpr ⟨b,hb,by omega⟩)
    obtain ⟨b,hb,he⟩ := mem_image.mp h
    exact mem_union_left _ (mem_image.mpr ⟨b,hb,by omega⟩)
  intro i _
  rw [points_size hw]
  have hb : (bans W u t K i).card ≤ (forbidden u t K).card + (forbidden u t K).card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  apply (Nat.mul_le_mul_right _ hb).trans
  convert forbidden_size hk ht hs using 1
  ring

lemma difference {i j : ℕ} (hw : 0 < W) (hk : 0 < K)
    (hi : i ∈ points W t) (hj : j ∈ points W t)
    (hlt : i < j) (h : j ∉ bans W u t K i) :
    W*t < (j-i)*(16*K) ∧ ∀ p : ℕ, p.Prime → p ∣ j-i → p ∣ W ∨ p ≤ u := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  have hab := Nat.lt_of_mul_lt_mul_left hlt
  have hd : b-a ∉ forbidden u t K := by
    intro h'
    apply h
    exact mem_union_left _ (mem_image.mpr
      ⟨b-a,h',by rw [←Nat.mul_add,Nat.add_sub_of_le hab.le]⟩)
  rw [←Nat.mul_sub]
  constructor
  · have hlo : t/(16*K) < b-a := by
      by_contra! he
      exact hd (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le he)))
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul (by positivity)).mp hlo) hw
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with hw|ht
  · exact Or.inl hw
  right
  by_contra! hlarge
  have hbt := (Nat.sub_le b a).trans (mem_Icc.mp hb).2
  have hpos : 0 < b-a := by omega
  have hp' := mem_primeSlice.mpr ⟨hp,hlarge,(Nat.le_of_dvd hpos ht).trans hbt⟩
  exact hd (mem_union_right _ (mem_biUnion.mpr
    ⟨p,hp',mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hbt⟩,ht⟩⟩))

lemma layout_of_points {j : ℕ} (hw : 0 < W) (hk : 0 < K)
    (hd : d ∣ W) (he : 2 ∣ W) (ha : ((W*2^j:ℕ):ℝ) ≤ H X)
    (hc : c * H X * (16*K) ≤ ((W*2^j:ℕ):ℝ))
    (hs : S ∈ layouts (points W (2^j)) (bans W (screen (Real.log X)) (2^j) K) K) :
    Layout X c d (W*2^j) (wheel (Real.log X) (W*2^j)) S := by
  obtain ⟨hsub,_,hv⟩ := mem_layouts.mp hs
  have hi (i : ℕ) (h : i ∈ S) := points_info hw (hsub h)
  have hp (p : ℕ) (hpr : p.Prime) (h : p ∣ W*2^j) : p ∣ W := by
    rcases hpr.dvd_mul.mp h with h|h
    · exact h
    exact (hpr.dvd_of_dvd_pow h).trans he
  have hdist (a b : ℕ) (h₁ : a ∈ S) (h₂ : b ∈ S) (hlt : a < b) :=
    difference hw hk (hsub h₁) (hsub h₂) hlt (hv a h₁ b h₂ hlt.ne)
  have hsep (a b : ℕ) (h₁ : a ∈ S) (h₂ : b ∈ S) (hlt : a < b) :
      c * H X < |(a:ℝ)-b| := by
    have ht := (hdist a b h₁ h₂ hlt).1
    have hh := hc.trans_lt (Nat.cast_lt.mpr ht)
    rw [Nat.cast_mul,Nat.cast_sub hlt.le,Nat.cast_mul,Nat.cast_ofNat] at hh
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
    exact lt_of_mul_lt_mul_right hh (by positivity)
  refine ⟨⟨fun i h => (hi i h).2.1,fun i h => hd.trans (hi i h).2.2,?_⟩,
    by positivity,dvd_mul_of_dvd_left hd _,fun i h => he.trans (hi i h).2.2,
    fun _ h h' i hh => (hp _ h h').trans (hi i hh).2.2,ha,?_⟩
  · rintro ⟨a,b⟩ h p hpr hpd
    obtain ⟨h₁,h₂,hlt⟩ := mem_edges.mp h
    rcases (hdist a b h₁ h₂ hlt).2 p hpr hpd with hm|hm
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _
    exact dvd_mul_of_dvd_right (hpr.dvd_primorial_iff.mpr hm) _
  intro a h₁ b h₂ hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact hsep _ _ h₁ h₂ h
  rw [abs_sub_comm]; exact hsep _ _ h₂ h₁ h

end
end Goldbach.Strings
