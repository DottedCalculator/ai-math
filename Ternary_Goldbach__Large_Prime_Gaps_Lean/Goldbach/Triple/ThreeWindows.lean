import Goldbach.Triple.Reverse

/-! # A common shift leaving few survivors in each of the three windows -/
namespace Goldbach.Triple
open Finset Translation
open scoped Classical
noncomputable section

variable {A D z u Q b J K : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {B : ℝ}

def allowance (D z u K : ℕ) (B : ℝ) :=
  (6:ℝ)*D*K + ((exceptional D z u).card:ℝ)*B

lemma total_possible {R : ℕ → ℕ → Prop} [∀ j, DecidablePred (R j)]
    [∀ t, DecidablePred (fun j => R j t)]
    (h : ∀ j ∈ Icc 1 (6*D), ((#((range z).filter (R j))):ℝ) ≤
        K + if j ∈ exceptional D z u then B else 0) :
    (∑ t ∈ range z, ((#((Icc 1 (6*D)).filter (fun j => R j t))):ℝ)) ≤
      allowance D z u K B := by
  have he : (∑ t ∈ range z, ((#((Icc 1 (6*D)).filter (fun j => R j t))):ℝ)) =
      ∑ j ∈ Icc 1 (6*D), ((#((range z).filter (R j))):ℝ) := by
    simp only [←sum_boole]
    rw [sum_comm]
  rw [he]
  apply (sum_le_sum h).trans_eq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
  have hf : ((Icc 1 (6*D)).filter (fun j => j ∈ exceptional D z u)) =
      exceptional D z u := filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
  rw [hf,Nat.card_Icc,Nat.add_sub_cancel,allowance]
  push_cast; rfl

lemma simultaneous_shift (hz : 0 < z) (hB : 0 ≤ B) (hs : CutoffBound z B)
    (hsize : ∀ p, (bans S p).card ≤ K)
    (hc : 4 * allowance D z u K B ≤ (J:ℝ)*z)
    (f g r : ℕ → ℕ) :
    ∃ t < z, (survivors D z u (bans S) f t).card ≤ J ∧
      (survivors D z u (bans S) g t).card ≤ J ∧ (backwards D z u S r t).card ≤ J := by
  let H := fun a t => ((survivors D z u (bans S) a t).card:ℝ)
  let G := fun t => ((backwards D z u S r t).card:ℝ)
  have hf (a : ℕ → ℕ) : ∑ t ∈ range z, H a t ≤ allowance D z u K B :=
    total_possible (R:=Possible D z u (bans S) a) (fun j hj => viability hB hs hsize hj)
  have hr : ∑ t ∈ range z, G t ≤ allowance D z u K (2*B) :=
    total_possible (R:=Back D z u S r) (fun j hj => reverse_viable hs hsize hj)
  have hsum : ∑ t ∈ range z, (H f t + H g t + G t) ≤ (J:ℝ)*z := by
    rw [sum_add_distrib,sum_add_distrib]
    apply (add_le_add (add_le_add (hf f) (hf g)) hr).trans
    apply le_trans _ hc
    unfold allowance
    linarith only [show 0 ≤ (D:ℝ)*K by positivity]
  obtain ⟨t,ht,hmin⟩ := exists_min_image (range z) (fun t => H f t+H g t+G t)
    (nonempty_range_iff.mpr hz.ne')
  have he := (sum_le_sum hmin).trans hsum
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at he
  have hh := le_of_mul_le_mul_right he (show (0:ℝ) < z by positivity)
  have hn (a : ℕ → ℕ) : 0 ≤ H a t := Nat.cast_nonneg _
  have hn' : 0 ≤ G t := Nat.cast_nonneg _
  refine ⟨t,mem_range.mp ht,Nat.cast_le (α:=ℝ) |>.mp ?_,Nat.cast_le (α:=ℝ) |>.mp ?_,
    Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  · exact (show H f t ≤ J by linarith [hn g])
  · exact (show H g t ≤ J by linarith [hn f])
  exact (show G t ≤ J by linarith [hn g,hn f])

lemma forward_sparse (hza : z ≤ A) (hzu : z ≤ u) {t : ℕ} (ht : t < z)
    (hq : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hb : Follows Q (prescribe (2*A) z (bans S) f t) b)
    (hs : (survivors (2*A) z u (bans S) f t).card ≤ J) :
    Sparse A Q b J := by
  intro x hx he
  apply le_trans _ hs
  apply card_le_card_of_injOn (fun s => s+centerShift (2*A) t-x)
  · intro s hh
    obtain ⟨hm,hc⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    have heq : s+centerShift (2*A) t = x+(s+centerShift (2*A) t-x) := by
      unfold centerShift; omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,congr_control hzu hq hb he hc heq⟩
    dsimp only [centerShift]; omega
  intro i hi j hj hij
  have h₁ := (mem_Icc.mp (mem_filter.mp hi).1).1
  have h₂ := (mem_Icc.mp (mem_filter.mp hj).1).1
  simp only [centerShift] at hij
  omega

lemma backward_sparse (hza : z ≤ A) (hzu : z ≤ u) {t : ℕ} (ht : t < z)
    (hq : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hb : Follows Q (reverseValues (2*A) z S f t) b)
    (hs : (backwards (2*A) z u S f t).card ≤ J) :
    Sparse A Q b J := by
  intro x hx he
  apply le_trans _ hs
  apply card_le_card_of_injOn (fun s => x+4*(2*A)+2*t-(s+1))
  · intro s hh
    obtain ⟨hm,hc⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    have heq : s+(x+4*(2*A)+2*t-(s+1))+1 = x+4*(2*A)+2*t := by omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,backwards_control hzu hq hb he hc heq⟩
    dsimp; omega
  intro i hi j hj hij
  have h₁ := (mem_Icc.mp (mem_filter.mp hi).1).2
  have h₂ := (mem_Icc.mp (mem_filter.mp hj).1).2
  dsimp at hij
  omega

theorem coordinated {N a : ℕ} (hz : 2 ≤ z) (hza : z ≤ A) (hzu : z ≤ u)
    (hQ : 0 < Q) (hd : A ∣ Q) (hq : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hN : ∀ p : ℕ, p.Prime → p ∣ Q → N ≡ 3 [MOD p])
    (P : Plan N A Q a S) (ha : Signs N A a)
    (hB : 0 ≤ B) (hs : CutoffBound z B) (hsize : 3*S.card ≤ K)
    (hc : 4 * allowance (2*A) z u K B ≤ (J:ℝ)*z) : Classes N A Q J S := by
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := simultaneous_shift (by omega : 0 < z) hB hs
    (fun p => (bans_size S p).trans hsize) hc P.a P.b P.c
  let P' := P.translate (dvd_mul_left A 2) hz hN t
  exact P'.classes hQ hd ha
    (fun _ h => forward_sparse hza hzu ht hq h h₁)
    (fun _ h => forward_sparse hza hzu ht hq h h₂)
    (fun _ h => backward_sparse hza hzu ht hq h h₃)

end
end Goldbach.Triple
