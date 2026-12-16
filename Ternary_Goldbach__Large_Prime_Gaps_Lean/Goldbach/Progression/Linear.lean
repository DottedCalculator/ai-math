import Goldbach.Weights.Euler
import Goldbach.Translation
import Mathlib.Data.Int.Interval

/-! # Counting divisors and omitting small primes in a short progression -/
namespace Goldbach.Progression
open Finset Weights Real
noncomputable section
open Classical

def term (a : ℤ) (b j : ℕ) := (b:ℤ)*j-a
def size (a : ℤ) (b j : ℕ) := (term a b j).natAbs

variable {a : ℤ} {b j i m Y r u R : ℕ} {S P : Finset ℕ}

lemma residue (hc : b.Coprime a.natAbs) (hi : m ∣ size a b i) (hj : m ∣ size a b j) :
    i ≡ j [MOD m] := by
  have hi' : (m:ℤ) ∣ term a b i := Int.natCast_dvd.mpr hi
  have hj' : (m:ℤ) ∣ term a b j := Int.natCast_dvd.mpr hj
  have hm : m.Coprime b := by
    apply Nat.coprime_of_dvd
    intro r hr hd he
    have h : (r:ℤ) ∣ term a b i := (Int.natCast_dvd_natCast.mpr hd).trans hi'
    have h' := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr he) (i:ℤ)
    have hh := dvd_sub h' h
    rw [term,sub_sub_cancel] at hh
    exact hr.coprime_iff_not_dvd.mp (hc.of_dvd_left he) (Int.natCast_dvd.mp hh)
  apply Nat.ModEq.cancel_left_of_coprime hm.gcd_eq_one
  rw [Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
  simpa only [term,sub_sub_sub_cancel_right] using dvd_sub hj' hi'

lemma counting (hc : b.Coprime a.natAbs) (hm : 0 < m) (hy : m ≤ Y)
    (hs : S ⊆ range Y) (hd : ∀ j ∈ S, m ∣ size a b j) :
    (S.card:ℝ) ≤ 2*Y/m := by
  have h : S.card ≤ (range (Y/m+1)).card := by
    refine card_le_card_of_injOn (fun j => j/m) ?_ ?_
    · exact fun j hj => mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (hs hj)).le))
    intro i hi j hj he
    have h₁ : i%m = j%m := residue hc (hd i hi) (hd j hj)
    have h₂ : i/m = j/m := he
    have heq := Nat.div_add_mod i m
    rw [h₁,h₂,Nat.div_add_mod] at heq
    exact heq.symm
  rw [card_range] at h
  have h₀ := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at h₀
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (show S.card*m ≤ 2*Y by have := Nat.div_mul_le_self Y m; omega)

lemma short_terms (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) (hs : ∀ i ∈ S, (size a b i:ℝ) < x) :
    (S.card:ℝ) ≤ 2*x+1 := by
  let n := ⌊x⌋₊
  have h : S.card ≤ (Icc (-(n:ℤ)) n).card := by
    apply card_le_card_of_injOn (term a b)
    · intro i hi
      have h : (term a b i).natAbs ≤ n := Nat.le_floor (hs _ hi).le
      exact mem_Icc.mpr (by omega)
    intro i _ j _ h
    exact Int.ofNat_inj.mp (mul_left_cancel₀ (by positivity : (b:ℤ) ≠ 0)
      (sub_left_inj.mp (show (b:ℤ)*i-a = ↑b*j-a from h)))
  rw [Int.card_Icc] at h
  have he : (S.card:ℝ) ≤ 2*n+1 := by exact_mod_cast (show S.card ≤ 2*n+1 by omega)
  exact he.trans (by gcongr; exact Nat.floor_le hx)

lemma excluded_residue (hr : r.Prime) (h : b < r) (hb : 0 < b) (a : ℤ) :
    ∃ c : ℕ, ∀ j : ℕ, j ≡ c [MOD r] → r ∣ size a b j := by
  have hc := (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb h)).symm
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hr.one_lt
  have h₀ : b*k ≡ 1 [MOD r] := hk.trans (Nat.mod_eq_of_lt hr.one_lt).symm
  let w := (a % r).toNat
  have hw : (w:ℤ) ≡ a [ZMOD (r:ℤ)] := by
    unfold w
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hr.ne_zero))]
    exact Int.mod_modEq _ _
  refine ⟨k*w,?_⟩
  intro j hj
  have h₁ := hj.mul_left b
  rw [←mul_assoc] at h₁
  have h₂ : b*j ≡ w [MOD r] := by simpa using h₁.trans (h₀.mul_right w)
  have h₃ := (Int.natCast_modEq_iff.mpr h₂).trans hw
  rw [Nat.cast_mul] at h₃
  exact Int.natCast_dvd.mp h₃.symm.dvd

def Missing (P S : Finset ℕ) := ∀ p ∈ P, ∃ c : ℕ, ∀ j ∈ S, ¬j ≡ c [MOD p]

lemma Missing.sub {T : Finset ℕ} (h : Missing P S) (ht : T ⊆ S) : Missing P T := by
  intro p hp
  obtain ⟨c,hc⟩ := h p hp
  exact ⟨c,fun j hj => hc j (ht hj)⟩

lemma one_prime (hr : r.Prime) (S : Finset ℕ) :
    ∃ T ⊆ S, (S.card:ℝ) ≤ T.card * (1 + v r) ∧ ∃ c : ℕ, ∀ j ∈ T, ¬j ≡ c [MOD r] := by
  let F (c : ℕ) := S.filter (fun i => i%r = c)
  obtain ⟨c,hc,hmin⟩ := exists_min_image (range r) (fun i => (F i).card)
    (nonempty_range_iff.mpr hr.ne_zero)
  have hle : (range r).card * (F c).card ≤ S.card := by
    have hh := sum_le_sum hmin
    rw [sum_const,smul_eq_mul] at hh
    exact hh.trans ((sum_card_fiberwise_eq_card_filter S (range r) (·%r)).trans_le (card_filter_le ..))
  rw [card_range] at hle
  let T := S \ F c
  refine ⟨T,sdiff_subset,?_,c,?_⟩
  · have ht := card_le_card_sdiff_add_card (s:=S) (t:=F c)
    have hv : (r:ℝ) * (F c).card ≤ S.card := by exact_mod_cast hle
    have he : (S.card:ℝ) ≤ T.card + (F c).card := by exact_mod_cast ht
    have hr' : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
    unfold v
    rw [mul_add,mul_one,mul_one_div]
    apply le_trans (b:=(T.card:ℝ) + (F c).card) he
    gcongr
    rw [le_div_iff₀ (by linarith : 0 < (r:ℝ)-1)]
    linarith
  intro j hj he
  obtain ⟨hs,hno⟩ := mem_sdiff.mp hj
  exact hno (mem_filter.mpr ⟨hs,Eq.trans he (Nat.mod_eq_of_lt (mem_range.mp hc))⟩)

lemma thin (hp : Primes P) (S : Finset ℕ) :
    ∃ T ⊆ S, (S.card:ℝ) ≤ T.card * euler P ∧ Missing P T := by
  induction P using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,by simp [euler],by simp [Missing]⟩
  | @insert p P hn ih =>
    have hp' := hp p (mem_insert_self ..)
    have hP := hp.sub (subset_insert p P)
    obtain ⟨U,hu,hc,hmiss⟩ := ih hP
    obtain ⟨T,ht,hle,c,hc'⟩ := one_prime hp' U
    refine ⟨T,ht.trans hu,hc.trans ?_,?_⟩
    · simpa only [euler,prod_insert hn,mul_assoc] using
        mul_le_mul_of_nonneg_right hle (euler_pos hP).le
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact ⟨c,hc'⟩
    exact hmiss.sub ht r hr

lemma no_medium {B : ℝ} (hcut : CutoffBound Y B) (hS : S ⊆ range Y)
    (hb : 0 < b) (hR : b ≤ R)
    (h : ∀ j ∈ S, ∀ p : ℕ, p.Prime → R < p → p ≤ u → ¬p ∣ size a b j) :
    (S.card:ℝ) ≤ B * euler (primeSlice u Y) * euler R.primesLE := by
  obtain ⟨S₁,h₁,hc,h₁'⟩ := thin (primes_le R) S
  obtain ⟨S₂,h₂,hc',h₂'⟩ := thin (slice_primes u Y) S₁
  have h₃ := h₂.trans h₁
  have hmiss : Missing Y.primesLE S₂ := by
    intro p hp
    obtain ⟨hpY,hp⟩ := Nat.mem_primesLE.mp hp
    by_cases hu : u < p
    · exact h₂' p (mem_primeSlice.mpr ⟨hp,hu,hpY⟩)
    by_cases hr : p ≤ R
    · exact h₁'.sub h₂ p (Nat.mem_primesLE.mpr ⟨hr,hp⟩)
    obtain ⟨c,hc⟩ := excluded_residue hp (hR.trans_lt (lt_of_not_ge hr)) hb a
    exact ⟨c,fun j hj he => h j (h₃ hj) p hp (lt_of_not_ge hr) (le_of_not_gt hu) (hc j he)⟩
  unfold Missing at hmiss
  choose! f hf using hmiss
  have he := hcut f S₂ (h₃.trans hS) (fun j hj p hp hy =>
    hf p (Nat.mem_primesLE.mpr ⟨hy,hp⟩) j hj)
  exact hc.trans (mul_le_mul_of_nonneg_right
    (hc'.trans (mul_le_mul_of_nonneg_right he (euler_pos (slice_primes u Y)).le))
    (euler_pos (primes_le _)).le)

end
end Goldbach.Progression
