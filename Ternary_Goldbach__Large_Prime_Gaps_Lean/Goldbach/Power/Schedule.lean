import Goldbach.Power.Grid

/-! # A one-parameter family of finite systems

Every positive distance is the absolute value of one of a fixed number
of affine forms. On the chosen ray each is injective and comparable to
the parameter. This also lets us count lengths after the analytic step.
-/
namespace Goldbach.Power
open Finset
noncomputable section
open Classical

structure Schedule (k b : ℕ) where
  K : ℕ
  G : ℕ
  L : ℕ
  T : ℕ
  S : ℕ → Finset ℕ
  E : ℕ → Finset Route
  F : Finset (ℕ → ℕ)
  pos : 0 < L
  size : ∀ t, (S t).card ≤ K+1
  count : ∀ t, (E t).card ≤ K
  id_mem : id ∈ F
  mono : ∀ f ∈ F, Set.InjOn f (Set.Ici T)
  range : ∀ f ∈ F, ∀ t, T ≤ t → t ≤ f t ∧ f t ≤ L*t
  widths : ∀ t, T ≤ t → ∀ e ∈ edges (S t), ∃ f ∈ F, width e = f t
  system : ∀ t, T ≤ t → Grid k b G (S t) (E t)

lemma affine_range {a c : ℤ} {L t : ℕ} (ha : 2 ≤ a.natAbs)
    (hl : a.natAbs < L) (ht : c.natAbs < t) :
    t ≤ (a*t+c).natAbs ∧ (a*t+c).natAbs ≤ L*t := by
  have h := Int.natAbs_sub_le (a*t+c) c
  rw [add_sub_cancel_right,Int.natAbs_mul,Int.natAbs_natCast] at h
  have hh := Int.natAbs_add_le (a*t) c
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  have h₁ := Nat.mul_le_mul_right t ha
  have h₂ := Nat.mul_le_mul_right t hl
  rw [Nat.succ_mul] at h₂
  omega

lemma affine_inj {a c : ℤ} {s t : ℕ} (ha : 2 ≤ a.natAbs)
    (hs : c.natAbs < s) (ht : c.natAbs < t)
    (h : (a*s+c).natAbs = (a*t+c).natAbs) : s = t := by
  rcases Int.natAbs_eq_natAbs_iff.mp h with h|h
  · exact Int.ofNat_inj.mp (mul_left_cancel₀ (show a ≠ 0 by omega) (add_right_cancel h))
  have he : a*(s+t:ℤ) = -(c+c) := by rw [mul_add]; omega
  have hh := congrArg Int.natAbs he
  rw [Int.natAbs_mul,←Nat.cast_add,Int.natAbs_natCast,Int.natAbs_neg] at hh
  have := Nat.le_mul_of_pos_left (s+t) (show 0 < a.natAbs by omega)
  have := Int.natAbs_add_le c c
  omega

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  {V : Finset (Vec ι)} {E : Finset (Link ι)} {k m b G : ℕ}

omit [Fintype ι] [LinearOrder ι] in
lemma one_in_diff {W : Finset (Vec ι)} (hz : 0 ∈ W) {v : Vec ι} (hv : v ∈ W) :
    v ∈ differences W := by simpa using in_diff hv hz

lemma make_schedule (P : Pattern V E k m) (hm : 2 ≤ m) (hr : ramseySize (Fintype.card Bool) k ≤ m)
    (hb : 0 < b) (hG : ∀ p : ℕ, p.Prime → p ≤ 2*(offsets V E).card → p ∣ G)
    (A : Vec ι) (l d : ℕ) (hd : 0 < d) (ha : Deep G b A)
    (ho : Oriented A (offsets V E ∪ directions E ∪ differences (offsets V E)))
    (hs : ∀ j : ℕ, Separation G (directions E) (differences (offsets V E))
      (aff A (base G b) (l+d*j))) : Nonempty (Schedule k b) := by
  let W := offsets V E
  let B : Vec ι := base G b
  let Z := (differences W).erase 0
  let a (v : Vec ι) := dot A v * (d:ℤ) * 2
  let c (v : Vec ι) := aff A B l v
  let L := Z.sup (fun v => (a v).natAbs) + 1
  let T := Z.sup (fun v => (c v).natAbs) + 1
  let j (t : ℕ) := l+d*(2*t)
  let f (t : ℕ) := value A B (j t)
  let g (v : Vec ι) (t : ℕ) := f t v
  have line (t : ℕ) (v : Vec ι) : aff A B (j t) v = a v*t+c v := by
    simp only [j,a,c,aff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have hl (v : Vec ι) (hv : v ∈ Z) : (a v).natAbs < L :=
    Nat.lt_succ_of_le (le_sup (f:=fun w => (a w).natAbs) hv)
  have ht (v : Vec ι) (hv : v ∈ Z) : (c v).natAbs < T :=
    Nat.lt_succ_of_le (le_sup (f:=fun w => (c w).natAbs) hv)
  have large (v : Vec ι) (hv : v ∈ Z) : 2 ≤ (a v).natAbs := by
    obtain ⟨hne,hv'⟩ := mem_erase.mp hv
    have hn := (ho v (mem_union_right _ hv') hne).1
    have h : dot A v * d ≠ 0 := mul_ne_zero hn (by positivity)
    rw [show a v = (dot A v * d)*2 from rfl,Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left 2 (Int.natAbs_pos.mpr h)
  have pos (t : ℕ) (ht' : T ≤ t) (v : Vec ι) (hv : v ∈ W) (hne : v ≠ 0) :
      0 < aff A B (j t) v := by
    have hv' := mem_erase.mpr ⟨hne,one_in_diff (show 0 ∈ W from zero_mem) hv⟩
    have h₁ := (ho v (mem_union_right _ (mem_erase.mp hv').2) hne).2
      ((bright_offsets P v hv).resolve_left hne)
    have h₂ : 0 < a v := by unfold a; positivity
    have h₃ := (ht v hv').trans_le ht'
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ a v by omega) (Int.natCast_nonneg t)
    rw [one_mul] at hh
    rw [line]
    omega
  refine ⟨⟨W.card+E.card,G,L,T,fun t => W.image (f t),fun t => E.image (route (f t)),
    insert id (Z.image g),Nat.succ_pos _,fun _ => card_image_le.trans (by omega),
    fun _ => card_image_le.trans (by omega),mem_insert_self ..,?_,?_,?_,?_⟩⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact Function.injective_id.injOn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    intro s hs' t ht' he
    change (aff A B (j s) v).natAbs = (aff A B (j t) v).natAbs at he
    rw [line,line] at he
    exact affine_inj (large v hv) ((ht v hv).trans_le hs') ((ht v hv).trans_le ht') he
  · intro u hu t ht'
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨le_rfl,Nat.le_mul_of_pos_left t (Nat.succ_pos _)⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    change t ≤ (aff A B (j t) v).natAbs ∧ (aff A B (j t) v).natAbs ≤ L*t
    rw [line]
    exact affine_range (large v hv) (hl v hv) ((ht v hv).trans_le ht')
  · rintro t ht' ⟨x,y⟩ he
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
    change x ∈ W.image (f t) at hx
    change y ∈ W.image (f t) at hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    change f t v < f t w at hxy
    have hne : w ≠ v := fun h => hxy.ne' (congrArg (f t) h)
    refine ⟨g (w-v),mem_insert_of_mem (mem_image_of_mem _
      (mem_erase.mpr ⟨sub_ne_zero.mpr hne,in_diff hw hv⟩)),?_⟩
    have hn (v : Vec ι) (hv : v ∈ W) : 0 ≤ aff A B (j t) v := by
      by_cases h : v = 0
      · simp [h,aff]
      exact (pos t ht' v hv h).le
    change f t w - f t v = (aff A B (j t) (w-v)).natAbs
    rw [aff_sub]
    unfold f value at *
    have := hn v hv
    have := hn w hw
    omega
  exact fun t ht' => grid P hm hr hb hG ha (hs (2*t)) (pos t ht')

omit [Fintype ι] [LinearOrder ι] in
theorem schedule (hk : 1 ≤ k) (hb : 0 < b) : Nonempty (Schedule k b) := by
  let m := max 2 (ramseySize (Fintype.card Bool) k)
  have hm : 2 ≤ m := le_max_left ..
  obtain ⟨τ,ft,ord,V,E,P⟩ := pattern hk hm
  let n := 2 * (offsets V E).card + (directions E).card + 2
  let G := n.factorial
  have hg : 0 < G := Nat.factorial_pos n
  have hh : 2 ∣ G := Nat.dvd_factorial (by decide) (by unfold n; omega)
  have hG (p : ℕ) (hp : p.Prime) (h : p ≤ 2 * (offsets V E).card) : p ∣ G :=
    Nat.dvd_factorial hp.pos (by unfold n; omega)
  obtain ⟨A,l,d,hd,ha,ho,hs⟩ := separate hg hh hb (directions E)
    (differences (offsets V E)) (offsets V E) (lead_dirs P) (fun p hp h =>
      lt_of_not_ge (fun he => h (Nat.dvd_factorial hp.pos (by unfold n; omega))))
  exact make_schedule P hm (le_max_right ..) hb hG A l d hd ha ho hs

end
end Goldbach.Power
