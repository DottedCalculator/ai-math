import Goldbach.Translation

/-! # Finite averaging inequality and CRT realization of the preliminary sieve -/

namespace Goldbach.Translation
open Finset
open scoped Classical
noncomputable section

variable {k K D u z Q a j : ℕ} {ex : ℕ → Finset ℕ}

def viable (D z u : ℕ) (ex : ℕ → Finset ℕ) (v : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (range z).filter (Possible D z u ex v j)

def survivors (D z u : ℕ) (ex : ℕ → Finset ℕ) (v : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Icc 1 (6*D)).filter (fun j => Possible D z u ex v j t)

lemma limited {v : ℕ → ℕ} (hsize : ∀ p, (ex p).card ≤ K)
    {p : ℕ} (hfree : Free D z u j p) : (viable D z u ex v j).card ≤ K := by
  have inj : Set.InjOn (fun t => centerShift D t % p) (viable D z u ex v j) := by
    intro i hi t ht h
    obtain ⟨hi,_⟩ := mem_filter.mp hi
    obtain ⟨ht,_⟩ := mem_filter.mp ht
    have h' : i ≡ t [MOD p] := Nat.ModEq.add_left_cancel' (2*D+1) h
    exact h'.eq_of_lt_of_lt ((mem_range.mp hi).trans hfree.2.1)
      ((mem_range.mp ht).trans hfree.2.1)
  have sub : Set.MapsTo (fun t => centerShift D t % p) (viable D z u ex v j)
      ((ex p).image (· % p)) := by
    intro t ht
    have h := (mem_filter.mp ht).2.2 p hfree
    by_contra hn
    exact h fun b hb he => hn (mem_image.mpr ⟨b,hb,he.symm⟩)
  exact (card_le_card_of_injOn _ sub inj).trans (card_image_le.trans (hsize p))

lemma viability {v : ℕ → ℕ} {B : ℝ} (_hB : 0 ≤ B) (hs : CutoffBound z B)
    (hsize : ∀ p, (ex p).card ≤ K) (hj : j ∈ Icc 1 (6*D)) :
    ((viable D z u ex v j).card:ℝ) ≤
      (K:ℝ) + if j ∈ exceptional D z u then B else 0 := by
  split
  · apply le_add_of_nonneg_of_le (Nat.cast_nonneg K)
    exact hs (fun p => minusMod p (v p+j) (2*D+1)) _ (filter_subset ..)
      (fun _ h => (mem_filter.mp h).2.1)
  · next hn =>
    rw [add_zero]
    have hh : ∃ p, Free D z u j p := by
      by_contra hh
      exact hn (mem_filter.mpr ⟨hj,hh⟩)
    obtain ⟨p,hp⟩ := hh
    exact_mod_cast (limited (v:=v) hsize hp)

lemma average (v : ℕ → ℕ) {B : ℝ} (hz : 0 < z) (hB : 0 ≤ B) (hs : CutoffBound z B)
    (hsize : ∀ p, (ex p).card ≤ K) :
    ∃ t < z, ((survivors D z u ex v t).card:ℝ) * z ≤
      (6:ℝ)*D*K + ((exceptional D z u).card:ℝ)*B := by
  have hsum : ∑ t ∈ range z, ((survivors D z u ex v t).card:ℝ) =
      ∑ i ∈ Icc 1 (6*D), ((viable D z u ex v i).card:ℝ) := by
    simp only [survivors,viable,← sum_boole]
    exact sum_comm
  have hav : ∑ t ∈ range z, ((survivors D z u ex v t).card:ℝ) ≤
      (6:ℝ)*D*K + ((exceptional D z u).card:ℝ)*B := by
    rw [hsum]
    apply (sum_le_sum (fun i hi => viability (D:=D) (v:=v) (u:=u) hB hs hsize hi)).trans_eq
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
    have hf : ((Icc 1 (6*D)).filter (fun i => i ∈ exceptional D z u)) = exceptional D z u :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
    rw [hf,Nat.card_Icc,Nat.add_sub_cancel]
    push_cast; rfl
  obtain ⟨t,ht,hmin⟩ := exists_min_image (range z)
    (fun t => ((survivors D z u ex v t).card:ℝ)) (nonempty_range_iff.mpr hz.ne')
  refine ⟨t,mem_range.mp ht,?_⟩
  have hle := sum_le_sum hmin
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hle
  exact hle.trans hav

theorem sparse_of_shift {b t : ℕ} {v : ℕ → ℕ} (hzD : z ≤ D) (hzu : z ≤ u) (ht : t < z)
    (huQ : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hb : ∀ p : ℕ, p.Prime → p ∣ Q → b ≡ prescribe D z ex v t p [MOD p])
    {J : ℕ} (hJ : (survivors D z u ex v t).card ≤ J) :
    Sparse D Q b J := by
  intro x hx he
  refine le_trans (card_le_card_of_injOn (fun s => s + centerShift D t - x) ?_ ?_) hJ
  · intro s hs
    obtain ⟨hmem,hcop⟩ := mem_filter.mp hs
    obtain ⟨hl,hu⟩ := mem_Icc.mp hmem
    have hshift : s + centerShift D t = x + (s + centerShift D t - x) := by
      unfold centerShift; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr (by change 1 ≤ s + centerShift D t - x ∧ s + centerShift D t - x ≤ 6*D; simp only [centerShift] at *; omega),
      congr_control hzu huQ hb he hcop hshift⟩
  intro s hs r hr heq
  have hs' := (mem_Icc.mp (mem_filter.mp hs).1).1
  have hr' := (mem_Icc.mp (mem_filter.mp hr).1).1
  dsimp [centerShift] at heq
  omega

theorem finite_cover {J : ℕ} {B : ℝ} (hD : 0 < D) (hz : 0 < z)
    (hzD : z ≤ D) (hzu : z ≤ u)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ cutoff k → p ∣ D)
    (hB : 0 ≤ B) (hs : CutoffBound z B)
    (budget : (6:ℝ)*D*cutoff k + ((exceptional D z u).card:ℝ)*B ≤ (J:ℝ)*z) :
    Cover D (D * primorial u) J k := by
  let Q := D * primorial u
  have hQ : 0 < Q := Nat.mul_pos hD (primorial_pos u)
  have huQ : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q := fun p hp hu =>
    dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr hu) _
  refine ⟨hQ,dvd_mul_right _ _,?_⟩
  intro a ex hsize hok
  obtain ⟨v,hv,hperm⟩ := local_values hsize hsmall hok
  obtain ⟨t,ht,hle⟩ := average (D:=D) (u:=u) v hz hB hs hsize
  have hJ : (survivors D z u ex v t).card ≤ J := by
    exact_mod_cast le_of_mul_le_mul_right (hle.trans budget) (by positivity : 0 < (z:ℝ))
  have he : ∀ p, p ∣ D → prescribe D z ex v t p = a := by
    intro p hp
    simp [prescribe,hp,hv _ hp]
  obtain ⟨b,hb,hb'⟩ := recover hQ.ne' (dvd_mul_right _ _) he
  refine ⟨b,hb,sparse_of_shift hzD hzu ht huQ hb' hJ,?_⟩
  intro p hp hd w hw heq
  have h : avoids ex p (prescribe D z ex v t p) := by
    unfold prescribe
    split
    · next h => exact h.2.2
    exact hperm _ hp
  exact h w hw ((hb' p hp hd).symm.trans heq)

end
end Goldbach.Translation
