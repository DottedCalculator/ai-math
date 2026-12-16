import Goldbach.Power.Pattern
import Goldbach.Power.Avoid

/-! # Linear forms on the block coordinates -/
namespace Goldbach.Power
open Finset
noncomputable section
open Classical
variable {ι : Type} [Fintype ι]

def dot (a v : Vec ι) := ∑ i, a i * v i

@[simp] lemma dot_zero (a : Vec ι) : dot a 0 = 0 := by simp [dot]

lemma dot_add (a v w : Vec ι) : dot a (v+w) = dot a v + dot a w := by
  simp [dot,mul_add,sum_add_distrib]

lemma dot_sub (a v w : Vec ι) : dot a (v-w) = dot a v - dot a w := by
  simp [dot,mul_sub,sum_sub_distrib]

lemma dot_scale (a v : Vec ι) (c : ℤ) : dot a (fun i => c * v i) = c * dot a v := by
  simp only [dot,mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm ..)

def aff (a b : Vec ι) (t : ℕ) (v : Vec ι) := dot a v * t + dot b v

lemma aff_add (a b : Vec ι) (t : ℕ) (v w : Vec ι) :
    aff a b t (v+w) = aff a b t v + aff a b t w := by
  rw [aff,aff,aff,dot_add,dot_add]; ring

lemma aff_sub (a b : Vec ι) (t : ℕ) (v w : Vec ι) :
    aff a b t (v-w) = aff a b t v - aff a b t w := by
  rw [aff,aff,aff,dot_sub,dot_sub]; ring

variable [LinearOrder ι] {x y : Vec ι} {i j : ι}

def Last (v : Vec ι) (i : ι) := v i ≠ 0 ∧ ∀ j, i < j → v j = 0

def Bright (v : Vec ι) := ∃ i, 0 < v i ∧ ∀ j, i < j → v j = 0

omit [Fintype ι] in
lemma Leading.bright (h : Leading x) : Bright x := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨_,by omega,hh⟩

omit [Fintype ι] in
lemma Bright.add (hx : Bright x) (hy : Bright y) : Bright (x+y) := by
  obtain ⟨i,hi,hi'⟩ := hx
  obtain ⟨j,hj,hj'⟩ := hy
  rcases lt_trichotomy i j with h|rfl|h
  · refine ⟨j,by simpa [hi' j h],fun l hl => ?_⟩
    simp [hi' l (h.trans hl),hj' l hl]
  · refine ⟨i,add_pos hi hj,fun l hl => ?_⟩
    simp [hi' l hl,hj' l hl]
  refine ⟨i,by simpa [hj' i h],fun l hl => ?_⟩
  simp [hj' l (h.trans hl),hi' l hl]

lemma last_exists (hx : x ≠ 0) : ∃ i, Last x i := by
  let S := univ.filter fun i => x i ≠ 0
  have h : S.Nonempty := by
    by_contra hs
    apply hx
    exact funext (fun i => by_contra fun hi =>
      hs ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
  exact ⟨S.max' h,(mem_filter.mp (max'_mem S h)).2,fun j hj => by_contra fun hj' =>
    hj.not_ge (le_max' S j (mem_filter.mpr ⟨mem_univ j,hj'⟩))⟩

def Oriented (A : Vec ι) (S : Finset (Vec ι)) :=
  ∀ v ∈ S, v ≠ 0 → dot A v ≠ 0 ∧ (Bright v → 0 < dot A v)

def bump (a : Vec ι) (i : ι) (c : ℤ) : Vec ι := fun j => a j + if i = j then c else 0

lemma dot_bump (a v : Vec ι) (i : ι) (c : ℤ) :
    dot (bump a i c) v = dot a v + c*v i := by
  simp [dot,bump,add_mul,sum_add_distrib,ite_mul]

lemma orient (S H : Finset (Vec ι)) (D : ℕ) (hD : 0 < D) (pr : Finset ℕ)
    (hp : ∀ p ∈ pr, p.Prime ∧ H.card < p ∧ ¬p ∣ D)
    (hh : ∀ x ∈ H, Leading x) :
    ∃ A : Vec ι, (∀ x, (D:ℤ) ∣ dot A x) ∧ Oriented A S ∧
      ∀ x ∈ H, ∀ p ∈ pr, ¬(p:ℤ) ∣ dot A x := by
  have step (T : Finset ι) : ∃ A : Vec ι, (∀ x, (D:ℤ) ∣ dot A x) ∧
      (∀ i ∈ T, ∀ v ∈ S, Last v i →
        dot A v ≠ 0 ∧ (0 < v i → 0 < dot A v)) ∧
      (∀ i ∈ T, ∀ v ∈ H, TopAt v i → ∀ p ∈ pr, ¬(p:ℤ) ∣ dot A v) := by
    induction T using Finset.induction_on_max with
    | empty => exact ⟨0,by simp [dot],by simp,by simp⟩
    | insert i T hT ih =>
      obtain ⟨a,hd,ha,hb⟩ := ih
      obtain ⟨l,r,hr,hl⟩ := avoid_progression H (fun _ => (D:ℤ)) (dot a) pr
        (fun p h => ⟨(hp p h).1,(hp p h).2.1,fun _ _ h' =>
          ((hp p h).2.2 (Int.natCast_dvd_natCast.mp h')).elim⟩)
      let t := S.sup (fun v => (dot a v).natAbs) + 1
      let c : ℤ := (D:ℤ) * ↑(l+r*t : ℕ)
      have hc (v : Vec ι) (hv : v ∈ S) : ↑(dot a v).natAbs < c := by
        have ht : (dot a v).natAbs < t := Nat.lt_succ_of_le (le_sup (f:=fun w => (dot a w).natAbs) hv)
        have hle : t ≤ D*(l+r*t) :=
          (Nat.le_mul_of_pos_left t hr).trans
            ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ hD))
        unfold c
        rw [←Nat.cast_mul]
        exact Int.ofNat_lt.mpr (ht.trans_le hle)
      refine ⟨bump a i c,fun x => ?_,?_,?_⟩
      · rw [dot_bump]
        exact dvd_add (hd x) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
      · intro j hj v hv h
        rw [dot_bump]
        rcases mem_insert.mp hj with rfl|hj
        · have h₁ := hc v hv
          have h₂ := h.1
          have h₃ : 0 ≤ c := by omega
          rcases lt_or_gt_of_ne h₂ with hneg|hpos
          · have hh := mul_le_mul_of_nonneg_left (show v j ≤ -1 by omega) h₃
            rw [mul_neg_one] at hh
            omega
          have hh := mul_le_mul_of_nonneg_left (show 1 ≤ v j by omega) h₃
          rw [mul_one] at hh
          omega
        rw [h.2 i (hT _ hj),mul_zero,add_zero]
        exact ha j hj v hv h
      intro j hj v hv h p hpr
      rw [dot_bump]
      rcases mem_insert.mp hj with rfl|hj
      · rw [h.1,mul_one,add_comm]
        exact hl t p hpr v hv
      rw [h.2 i (hT _ hj),mul_zero,add_zero]
      exact hb j hj v hv h p hpr
  obtain ⟨A,hD',ha,hb⟩ := step univ
  refine ⟨A,hD',?_,?_⟩
  · intro v hv hne
    obtain ⟨i,hi⟩ := last_exists hne
    refine ⟨(ha i (mem_univ _) v hv hi).1,?_⟩
    rintro ⟨j,hj,hj'⟩
    exact (ha j (mem_univ _) v hv ⟨hj.ne',hj'⟩).2 hj
  intro v hv
  obtain ⟨i,hi⟩ := hh v hv
  exact hb i (mem_univ _) v hv hi

end
end Goldbach.Power
