import Goldbach.Power.Forms

/-! # Prime powers at the small primes

The exponent attached to a coordinate increases by a factor of at
least b+1 as we descend one level. A direction has coefficient one at
its top, while both anchors vanish there and above.
-/
namespace Goldbach.Power
open Finset
noncomputable section
open Classical

variable {ι : Type} [Fintype ι] [LinearOrder ι] {b G p a : ℕ} {i j : ι}

def level (b : ℕ) (i : ι) := (b+1)^((univ.filter (i < ·)).card)

def height (ι : Type) [Fintype ι] [LinearOrder ι] (b : ℕ) :=
  (b+1) * (univ : Finset ι).sup (level b) + 1

def base (G b : ℕ) : Vec ι := fun i => (G:ℤ)^level b i

lemma descending (h : i < j) (b : ℕ) : (b+1)*level b j ≤ level b i := by
  have hsub : univ.filter (j < ·) ⊂ univ.filter (i < ·) := by
    rw [ssubset_iff_of_subset (show univ.filter (j < ·) ⊆ univ.filter (i < ·) from
      fun _ hx => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hx).2⟩)]
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,by simp⟩
  rw [level,level,mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by omega) (card_lt_card hsub)

lemma ceiling (i : ι) (b : ℕ) : (b+1)*level b i < height ι b :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (le_sup (f:=level b) (mem_univ i)))

lemma base_dvd (G b : ℕ) (v : Vec ι) : (G:ℤ) ∣ dot (base G b) v :=
  dvd_sum fun i _ => dvd_mul_of_dvd_left
    (dvd_pow_self _ (show level b i ≠ 0 from (pow_pos (Nat.succ_pos _) _).ne')) _

lemma low_dvd {v : Vec ι} (hv : Below v i) (G b : ℕ) :
    (G:ℤ)^(b*level b i) ∣ dot (base G b) v := by
  apply dvd_sum
  intro j _
  rcases lt_or_ge j i with h|h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ ((Nat.mul_le_mul_right _ (Nat.le_succ b)).trans
      (descending h b))) _
  simp [hv j h]

lemma top_rem {v : Vec ι} (hv : TopAt v i) (G : ℕ) (hb : 0 < b) :
    (G:ℤ)^(level b i+1) ∣ dot (base G b) v - (G:ℤ)^level b i := by
  unfold dot
  rw [←sum_erase_add _ _ (mem_univ i),hv.1,mul_one]
  change _ ∣ _ + (G:ℤ)^level b i - (G:ℤ)^level b i
  rw [add_sub_cancel_right]
  apply dvd_sum
  intro j hj
  rcases (mem_erase.mp hj).1.lt_or_gt with h|h
  · have hh := descending h b
    have hp : 0 < level b i := pow_pos (Nat.succ_pos _) _
    rw [add_mul,one_mul] at hh
    have := Nat.mul_pos hb hp
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : level b i+1 ≤ level b j)) _
  simp [hv.2 j h]

lemma split_top {y : ℤ} {k : ℕ} (h : (G:ℤ)^(k+1) ∣ y - (G:ℤ)^k) :
    ∃ w : ℤ, y = (G:ℤ)^k * (1 + G*w) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  rw [sub_eq_iff_eq_add.mp hw,pow_succ]; ring

lemma unit_factor (hp : p.Prime) (hd : p ∣ G) (w : ℤ) : ¬(p:ℤ) ∣ 1 + G*w := by
  have h := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) w
  rw [dvd_add_left h]
  exact fun he => hp.not_dvd_one (by exact_mod_cast he)

lemma top_ne_zero {v : Vec ι} (hv : Leading v) (hG : 2 ∣ G) (hg : 0 < G) (hb : 0 < b) :
    dot (base G b) v ≠ 0 := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨w,hw⟩ := split_top (top_rem hi G hb)
  rw [hw]
  exact mul_ne_zero (pow_ne_zero _ (by positivity)) (fun h =>
    unit_factor Nat.prime_two hG w (h.symm ▸ dvd_zero _))

lemma strip_power {k : ℕ} {g : ℤ} (hp : p.Prime) (hd : p ∣ G)
    (h : (G:ℤ)^(k+1) ∣ g-(G:ℤ)^k) (he : p^a ∣ g.natAbs^b) :
    p^a ∣ G^(b*k) := by
  obtain ⟨w,hw⟩ := split_top h
  have hc := hp.coprime_iff_not_dvd.mpr
    (show ¬p ∣ (1+(G:ℤ)*w).natAbs by rw [←Int.natCast_dvd]; exact unit_factor hp hd w)
  rw [hw,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_pow] at he
  rw [mul_comm b,pow_mul]
  exact ((hc.pow_left a).pow_right b).dvd_of_dvd_mul_right he

variable {A : Vec ι}

def Deep (G b : ℕ) (A : Vec ι) := ∀ v, (G:ℤ)^height ι b ∣ dot A v

lemma Deep.all (ha : Deep G b A) (t : ℕ) (v : Vec ι) :
    (G:ℤ) ∣ aff A (base G b) t v :=
  dvd_add (dvd_mul_of_dvd_left ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans (ha v)) _)
    (base_dvd ..)

lemma Deep.low (ha : Deep G b A) {v : Vec ι} (hv : Below v i) (t : ℕ) :
    (G:ℤ)^(b*level b i) ∣ aff A (base G b) t v := by
  have h := (Nat.mul_le_mul_right _ (Nat.le_succ b)).trans (ceiling i b).le
  exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ h).trans (ha v)) _) (low_dvd hv G b)

lemma Deep.top (ha : Deep G b A) (hb : 0 < b) {v : Vec ι} (hv : TopAt v i) (t : ℕ) :
    (G:ℤ)^(level b i+1) ∣ aff A (base G b) t v - (G:ℤ)^level b i := by
  have h := Nat.le_mul_of_pos_left (level b i) (Nat.succ_pos b)
  rw [aff,add_sub_assoc]
  exact dvd_add (dvd_mul_of_dvd_left
    ((pow_dvd_pow _ (Nat.succ_le_of_lt (h.trans_lt (ceiling i b)))).trans (ha v)) _)
    (top_rem hv G hb)

end
end Goldbach.Power
