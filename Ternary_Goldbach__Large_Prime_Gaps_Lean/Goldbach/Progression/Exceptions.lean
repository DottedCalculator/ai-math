import Goldbach.Progression.Divisors
import Goldbach.Progression.Windows
import Goldbach.Exceptional

/-! # Which translates survive on the reversed row? -/
namespace Goldbach.Progression
open Finset Real Weights Triple Translation
noncomputable section
open Classical

def misses (a : ℤ) (b N t u : ℕ) :=
  (primeSlice t u).filter (fun p => ¬p ∣ size a b N)

def reserved (D t u : ℕ) := (primeSlice t u).filter (· ∣ D)

def multiples (Y : ℕ) (a : ℤ) (b : ℕ) (P : Finset ℕ) :=
  P.biUnion fun p => (range Y).filter (fun j => p ∣ size a b j)

def short (Y : ℕ) (a : ℤ) (b t : ℕ) :=
  (range Y).filter fun j => (size a b j:ℝ) < (Y:ℝ)/t

def friable (Y : ℕ) (a : ℤ) (b t : ℕ) :=
  (range Y).filter fun j => (Y:ℝ)/t ≤ size a b j ∧ SmoothAt t (size a b j)

def sifted (Y : ℕ) (a : ℤ) (b R u : ℕ) :=
  (range Y).filter fun j => ∀ p : ℕ, p.Prime → R < p → p ≤ u → ¬p ∣ size a b j

variable {a : ℤ} {N b D Y t u z R : ℕ} {P : Finset ℕ}

lemma classify (hc : b.Coprime a.natAbs) (hD : 6*D < Y) (hz : z ≤ t)
    (ht : 0 < t) (hR : ∀ j ∈ range Y, size a b j ≤ R*u) :
    leftover N D z u ⊆
      multiples Y a b (misses a b N t u) ∪ multiples Y a b (reserved D t u) ∪
        short Y a b t ∪ friable Y a b t ∪ sifted Y a b R u := by
  intro j hj
  obtain ⟨hj,hno⟩ := mem_filter.mp hj
  have hy : j ∈ range Y := mem_range.mpr ((mem_Icc.mp hj).2.trans_lt hD)
  by_cases h : ∃ p ∈ primeSlice t u, p ∣ size a b j
  · obtain ⟨p,hp,hd⟩ := h
    obtain ⟨hr,hl,hu⟩ := mem_primeSlice.mp hp
    apply mem_union_left
    apply mem_union_left
    apply mem_union_left
    by_cases hpd : p ∣ D
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hpd⟩,mem_filter.mpr ⟨hy,hd⟩⟩)
    have hpn : ¬p ∣ size a b N :=
      fun h' => hno ⟨p,hr,hz.trans_lt hl,hu,hpd,residue hc h' hd⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hpn⟩,mem_filter.mpr ⟨hy,hd⟩⟩)
  by_cases hl : (size a b j:ℝ) < (Y:ℝ)/t
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,hl⟩)))
  have hlo := le_of_not_gt hl
  by_cases hs : SmoothAt t (size a b j)
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,hlo,hs⟩))
  unfold SmoothAt at hs
  push Not at hs
  obtain ⟨q,hq,hd,hgt⟩ := hs
  have hu : u < q := lt_of_not_ge fun he => h ⟨q,mem_primeSlice.mpr ⟨hq,hgt,he⟩,hd⟩
  have hpos : 0 < size a b j :=
    Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (show 0 < Y by omega))
      (Nat.cast_pos.mpr ht)) hlo)
  refine mem_union_right _ (mem_filter.mpr ⟨hy,?_⟩)
  intro r hr hrR hru hd'
  have hcop := (Nat.coprime_primes hr hq).mpr (hru.trans_lt hu).ne
  have hle := Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd hd' hd)
  exact (Nat.mul_lt_mul_of_le_of_lt hrR.le hu hr.pos).not_ge (hle.trans (hR _ hy))

lemma multiple_bound (hc : b.Coprime a.natAbs)
    (h : ∀ p ∈ P, 0 < p ∧ p ≤ Y) :
    ((multiples Y a b P).card:ℝ) ≤ 2*Y * ∑ p ∈ P, 1/(p:ℝ) := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [mul_one_div]
  exact counting hc (h _ hp).1 (h _ hp).2 (filter_subset ..)
    (fun _ hj => (mem_filter.mp hj).2)

lemma misses_bound {v : ℕ} (hc : b.Coprime a.natAbs) (hu : u ≤ v) (hy : u ≤ Y) :
    ((multiples Y a b (misses a b N t u)).card:ℝ) ≤
      2*Y * ∑ p ∈ misses a b N t v, 1/(p:ℝ) := by
  have h (p : ℕ) (hp : p ∈ misses a b N t u) := mem_primeSlice.mp (mem_filter.mp hp).1
  apply (multiple_bound hc (fun p hp => ⟨(h p hp).1.pos,(h p hp).2.2.trans hy⟩)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p hp
  exact mem_filter.mpr ⟨mem_primeSlice.mpr ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2.trans hu⟩,
    (mem_filter.mp hp).2⟩

lemma reserved_bound (hc : b.Coprime a.natAbs) (hd : 0 < D) (ht : 0 < t) (hy : u ≤ Y) :
    ((multiples Y a b (reserved D t u)).card:ℝ) ≤ 2*Y * (2*log D / t) := by
  have h (p : ℕ) (hp : p ∈ reserved D t u) := mem_primeSlice.mp (mem_filter.mp hp).1
  have hs : reserved D t u ⊆ D.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(h p hp).1,(mem_filter.mp hp).2,hd.ne'⟩
  apply (multiple_bound hc (fun p hp => ⟨(h p hp).1.pos,(h p hp).2.2.trans hy⟩)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum (s:=reserved D t u) (g:=fun _ => 1/(t:ℝ))
    (fun p hp => one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (h p hp).2.1.le))).trans
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans (factor_count hd))
    (Nat.cast_nonneg _)

end
end Goldbach.Progression
