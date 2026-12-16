import Goldbach.Triple.ThreeWindows

/-! # The third window for an arbitrary residue of the target

At a free prime the three prospective centres are c, c and N−2c.
In the reversed third interval a site j is therefore eliminated when
j and N are congruent. The cost of the other sites is counted separately.
-/
namespace Goldbach.Progression
open Finset Translation Triple
noncomputable section
open Classical
variable {A D p q Q z u N a b t x s j J K : ℕ} {B : ℝ}
  {S : Finset ℕ} {f : ℕ → ℕ}

def bans (N : ℕ) (S : Finset ℕ) (p : ℕ) :=
  (leftEx S p ∪ S) ∪ S.image (fun i => half p (N+i))

lemma bans_size (N : ℕ) (S : Finset ℕ) (p : ℕ) : (bans N S p).card ≤ 3*S.card := by
  have h : (leftEx S p).card ≤ S.card := card_image_le
  have he := (card_union_le (leftEx S p) S).trans (Nat.add_le_add_right h _)
  exact (card_union_le ..).trans ((Nat.add_le_add he card_image_le).trans (by omega))

lemma trial (hp : p.Prime) (hn : p ≠ 2) (ha : avoids (bans N S) p a) :
    Safe S p a a (minusMod p N (a+a)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi hd
    have he := mem_image_of_mem (minusMod p 0) hi
    apply ha _ (mem_union_left _ (mem_union_left _ he))
    exact Nat.ModEq.add_right_cancel' i (hd.modEq_zero_nat.trans (minusMod_spec hp.pos 0 i).symm)
  · exact fun i hi => ha _ (mem_union_left _ (mem_union_right _ hi))
  intro i hi hd
  apply ha _ (mem_union_right _ (mem_image_of_mem (fun i => half p (N+i)) hi))
  apply half_inv hp hn
  have he := (minusMod_spec hp.pos N (a+a)).add_right i
  rw [show minusMod p N (a+a)+(a+a)+i = (minusMod p N (a+a)+i)+(a+a) by omega] at he
  exact (Nat.add_modEq_right_iff.mpr hd).symm.trans he

def activeShift (N : ℕ) (S : Finset ℕ) (D z t p : ℕ) :=
  z < p ∧ ¬p ∣ D ∧ avoids (bans N S) p (centerShift D t)

def reverseValues (N D z : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (t p : ℕ) : ℕ :=
  if z < p ∧ ¬p ∣ D ∧ avoids (bans N S) p (centerShift D t) then minusMod p N (centerShift D t + centerShift D t) else f p

def translate (P : Plan N A q b S) (hD : A ∣ D) (hz : 2 ≤ z)
    (t : ℕ) : Plan N A q b S where
  a := prescribe D z (bans N S) P.a t
  b := prescribe D z (bans N S) P.b t
  c := reverseValues N D z S P.c t
  fixed₁ := fun p hp => by simp [prescribe,hp.trans hD,P.fixed₁ p hp]
  fixed₂ := fun p hp => by simp [prescribe,hp.trans hD,P.fixed₂ p hp]
  safe := by
    intro p hp hm
    by_cases he : activeShift N S D z t p <;> unfold activeShift at he
    · have hn : p ≠ 2 := by have := he.1; omega
      simpa only [prescribe,reverseValues,ite_eq_left he] using
        (trial hp hn he.2.2 : Safe S p _ _ _)
    simpa only [prescribe,reverseValues,ite_eq_right he] using P.safe p hp hm
  sum := by
    intro p hp hm
    by_cases he : activeShift N S D z t p <;> unfold activeShift at he
    · simp only [prescribe,reverseValues,ite_eq_left he]
      rw [add_comm]
      exact minusMod_spec hp.pos _ _
    simpa only [prescribe,reverseValues,ite_eq_right he] using P.sum p hp hm

def Useful (N D z u j p : ℕ) :=
  p.Prime ∧ z < p ∧ p ≤ u ∧ ¬p ∣ D ∧ N ≡ j [MOD p]

def leftover (N D z u : ℕ) :=
  (Icc 1 (6*D)).filter fun j => ¬∃ p, Useful N D z u j p

def Back (N D z u : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (j t : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ≤ z → p ≠ 2 →
    ¬t ≡ half p (minusMod p j (f p + 4*D+2)) [MOD p]) ∧
  (∀ p : ℕ, Useful N D z u j p → ¬avoids (bans N S) p (centerShift D t))

def backwards (N D z u : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  (Icc 1 (6*D)).filter (fun j => Back N D z u S f j t)

def shiftsBack (N D z u : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  (range z).filter (Back N D z u S f j)

lemma backwards_control (hzu : z ≤ u)
    (huQ : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (hb : Follows Q (reverseValues N D z S f t) b)
    (hx : x ≡ b [MOD Q]) (hs : Q.Coprime s)
    (he : s+j = x+4*D+2+2*t) : Back N D z u S f j t := by
  constructor
  · intro p hp hz hn ht
    have hd := huQ p hp (hz.trans hzu)
    have hpx : x ≡ f p [MOD p] := by
      simpa [reverseValues,not_lt.mpr hz] using (hx.of_dvd hd).trans (hb p hp hd)
    have hm := (ht.add ht).trans (half_spec hp hn _)
    have hmp := ((hpx.add_right (4*D+2)).add hm)
    have hv : s+j ≡ 0+j [MOD p] := by
      rw [zero_add,he,add_assoc x (4*D),two_mul]
      apply hmp.trans
      rw [←add_assoc (f p) (4*D),add_comm (f p + 4*D+2)]
      exact minusMod_spec hp.pos _ _
    exact hp.coprime_iff_not_dvd.mp (hs.of_dvd_left hd)
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hv))
  rintro p ⟨hp,hz,hpu,hnd,hpj⟩ hallow
  have hd := huQ p hp hpu
  let a := centerShift D t
  have hx' : x ≡ minusMod p N (a+a) [MOD p] := by
    simpa only [reverseValues,ite_eq_left (show z < p ∧ ¬p ∣ D ∧ avoids (bans N S) p
      (centerShift D t) from ⟨hz,hnd,hallow⟩)] using (hx.of_dvd hd).trans (hb p hp hd)
  have hmod := (hx'.add_right (a+a)).trans (minusMod_spec hp.pos N _)
  have heq : x+(a+a) = s+j := by unfold a centerShift; omega
  rw [heq] at hmod
  have hs' : s ≡ 0 [MOD p] := Nat.ModEq.add_right_cancel' j
    ((hmod.trans hpj).trans (by rw [zero_add]))
  exact hp.coprime_iff_not_dvd.mp (hs.of_dvd_left hd) (Nat.modEq_zero_iff_dvd.mp hs')

lemma reverse_viable (hs : CutoffBound z B)
    (hsize : ∀ p, (bans N S p).card ≤ K) (hj : j ∈ Icc 1 (6*D)) :
    ((shiftsBack N D z u S f j).card:ℝ) ≤
      (K:ℝ) + if j ∈ leftover N D z u then 2*B else 0 := by
  split
  · apply le_add_of_nonneg_of_le (Nat.cast_nonneg K)
    exact odd_cutoff hs _ (filter_subset ..)
      (fun p => half p (minusMod p j (f p + 4*D+2))) (fun _ h => (mem_filter.mp h).2.1)
  next hn =>
    rw [add_zero]
    have hh : ∃ p, Useful N D z u j p := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hj,h⟩)
    obtain ⟨p,hp⟩ := hh
    let T := shiftsBack N D z u S f j
    have hinj : Set.InjOn (fun t => centerShift D t % p) T := by
      intro a ha b hb he
      have h' : a ≡ b [MOD p] := Nat.ModEq.add_left_cancel' (2*D+1) he
      exact h'.eq_of_lt_of_lt ((mem_range.mp (mem_filter.mp ha).1).trans hp.2.1)
        ((mem_range.mp (mem_filter.mp hb).1).trans hp.2.1)
    have hsub : Set.MapsTo (fun t => centerShift D t % p) T ((bans N S p).image (· % p)) := by
      intro t ht
      have h := (mem_filter.mp ht).2.2 p hp
      by_contra h'
      exact h fun a ha he => h' (mem_image.mpr ⟨a,ha,he.symm⟩)
    exact_mod_cast (card_le_card_of_injOn _ hsub hinj).trans (card_image_le.trans (hsize p))

def reverseCost (N D z u K : ℕ) (B : ℝ) :=
  (6:ℝ)*D*K + ((leftover N D z u).card:ℝ)*B

lemma total_back {R : ℕ → ℕ → Prop} [∀ j, DecidablePred (R j)]
    [∀ t, DecidablePred (fun j => R j t)]
    (h : ∀ j ∈ Icc 1 (6*D), ((#((range z).filter (R j))):ℝ) ≤
        K + if j ∈ leftover N D z u then B else 0) :
    (∑ t ∈ range z, ((#((Icc 1 (6*D)).filter (fun j => R j t))):ℝ)) ≤
      reverseCost N D z u K B := by
  have he : (∑ t ∈ range z, ((#((Icc 1 (6*D)).filter (fun j => R j t))):ℝ)) =
      ∑ j ∈ Icc 1 (6*D), ((#((range z).filter (R j))):ℝ) := by
    simp only [←sum_boole]
    rw [sum_comm]
  rw [he]
  apply (sum_le_sum h).trans_eq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
  have hf : ((Icc 1 (6*D)).filter (fun j => j ∈ leftover N D z u)) =
      leftover N D z u := filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
  rw [hf,Nat.card_Icc,Nat.add_sub_cancel,reverseCost]
  push_cast; rfl

def cost (N D z u K : ℕ) (B : ℝ) :=
  2 * Triple.allowance D z u K B + reverseCost N D z u K (2*B)

lemma simultaneous_shift (hz : 0 < z) (hB : 0 ≤ B) (hs : CutoffBound z B)
    (hsize : ∀ p, (bans N S p).card ≤ K)
    (hc : cost N D z u K B ≤ (J:ℝ)*z)
    (f g r : ℕ → ℕ) :
    ∃ t < z, (survivors D z u (bans N S) f t).card ≤ J ∧
      (survivors D z u (bans N S) g t).card ≤ J ∧ (backwards N D z u S r t).card ≤ J := by
  let H := fun a t => ((survivors D z u (bans N S) a t).card:ℝ)
  let G := fun t => ((backwards N D z u S r t).card:ℝ)
  have hf (a : ℕ → ℕ) : ∑ t ∈ range z, H a t ≤ allowance D z u K B :=
    total_possible (R:=Possible D z u (bans N S) a) (fun j hj => viability hB hs hsize hj)
  have hr : ∑ t ∈ range z, G t ≤ reverseCost N D z u K (2*B) :=
    total_back (R:=Back N D z u S r) (fun j hj => reverse_viable hs hsize hj)
  have hsum : ∑ t ∈ range z, (H f t + H g t + G t) ≤ (J:ℝ)*z := by
    rw [sum_add_distrib,sum_add_distrib]
    apply (add_le_add (add_le_add (hf f) (hf g)) hr).trans
    apply le_trans _ hc
    unfold cost; rw [two_mul (allowance _ _ _ _ _)]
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
    (hb : Follows Q (prescribe (2*A) z (bans N S) f t) b)
    (hs : (survivors (2*A) z u (bans N S) f t).card ≤ J) :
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
    (hb : Follows Q (reverseValues N (2*A) z S f t) b)
    (hs : (backwards N (2*A) z u S f t).card ≤ J) :
    Sparse A Q b J := by
  intro x hx he
  apply le_trans _ hs
  apply card_le_card_of_injOn (fun s => x+4*(2*A)+2+2*t-s)
  · intro s hh
    obtain ⟨hm,hc⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    have heq : s+(x+4*(2*A)+2+2*t-s) = x+4*(2*A)+2+2*t := by omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,backwards_control hzu hq hb he hc heq⟩
    dsimp; omega
  intro i hi j hj hij
  have h₁ := (mem_Icc.mp (mem_filter.mp hi).1).2
  have h₂ := (mem_Icc.mp (mem_filter.mp hj).1).2
  dsimp at hij
  omega

theorem coordinated {N a : ℕ} (hz : 2 ≤ z) (hza : z ≤ A) (hzu : z ≤ u)
    (hQ : 0 < Q) (hd : A ∣ Q) (hq : ∀ p : ℕ, p.Prime → p ≤ u → p ∣ Q)
    (P : Plan N A Q a S) (ha : Signs N A a)
    (hB : 0 ≤ B) (hs : CutoffBound z B) (hsize : 3*S.card ≤ K)
    (hc : cost N (2*A) z u K B ≤ (J:ℝ)*z) : Classes N A Q J S := by
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := simultaneous_shift (by omega : 0 < z) hB hs
    (fun p => (bans_size N S p).trans hsize) hc P.a P.b P.c
  let P' := translate P (dvd_mul_left A 2) hz t
  exact P'.classes hQ hd ha
    (fun _ h => forward_sparse hza hzu ht hq h h₁)
    (fun _ h => forward_sparse hza hzu ht hq h h₂)
    (fun _ h => backward_sparse hza hzu ht hq h h₃)

end
end Goldbach.Progression
