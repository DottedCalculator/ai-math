import Analytic.Triple.Common

/-! # Extract distinct indices from a weighted count -/
namespace Goldbach.Triple
open Finset
noncomputable section
open Classical

variable {m v k K d t : ℕ} {M V b C U R : ℝ}

def good (m N : ℕ) (f g h : Signal) (x y : ℕ) :=
  0 < f x ∧ 0 < g y ∧ ∃ z ∈ range m, x+y+z ≡ N [MOD m] ∧ 0 < h z

def choices (m N : ℕ) (f g h : Signal) (x : ℕ) :=
  (range m).filter (good m N f g h x)

lemma many_starts (hM : 0 < M) {Y : ℕ → Finset ℕ} (hm : 0 < m)
    (hY : ∀ x ∈ range m, (Y x).card ≤ m)
    (ht : 2*M*m ≤ ∑ x ∈ range m, ((Y x).card:ℝ)) :
    Many M (fun x => x ∈ range m ∧ M ≤ (Y x).card) := by
  let S := (range m).filter (fun x => M ≤ (Y x).card)
  have he : (∑ x ∈ range m, ((Y x).card:ℝ)) ≤ (m:ℝ)*M + S.card*m := by
    calc
      _ ≤ ∑ x ∈ range m, (M + if M ≤ (Y x).card then (m:ℝ) else 0) := by
        apply sum_le_sum
        intro x hx
        split
        · exact le_add_of_nonneg_of_le hM.le (Nat.cast_le.mpr (hY _ hx))
        next h => simpa using (le_of_not_ge h)
      _ = _ := by rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  exact ⟨S,le_of_mul_le_mul_right (by linarith only [he,ht]) (by positivity : (0:ℝ) < m),
    fun _ h => mem_filter.mp h⟩

lemma one_term {x y N : ℕ} {f g h : Signal}
    (hf : 0 ≤ f x ∧ f x ≤ b) (hg : 0 ≤ g y ∧ g y ≤ b)
    (hh : ∀ z ∈ range m, 0 ≤ h z ∧ h z ≤ b) :
    (∑ z ∈ range m, if x+y+z ≡ N [MOD m] then f x*g y*h z else 0) ≤
      if good m N f g h x y then b^3 else 0 := by
  split
  · next he =>
    obtain ⟨_,_,z,hz,hmod,hpos⟩ := he
    rw [sum_eq_single_of_mem z hz,ite_eq_left hmod]
    · have hb := hf.1.trans hf.2
      rw [pow_succ,sq]
      exact mul_le_mul (mul_le_mul hf.2 hg.2 hg.1 hb) (hh z hz).2 hpos.le (by positivity)
    intro l hl hne
    exact ite_eq_right (fun h =>
      hne ((Nat.ModEq.add_left_cancel' (x+y) (h.trans hmod.symm)).eq_of_lt_of_lt
        (mem_range.mp hl) (mem_range.mp hz)))
  next hn =>
    apply sum_nonpos
    intro z hz
    split
    · next he =>
      apply le_of_not_gt
      intro hp
      have hfg := pos_of_mul_pos_left hp (hh _ hz).1
      exact hn ⟨pos_of_mul_pos_left hfg hg.1,pos_of_mul_pos_right hfg hf.1,
        z,hz,he,pos_of_mul_pos_right hp hfg.le⟩
    exact le_rfl

lemma count_bound {f g h : Signal} {N : ℕ}
    (hf : ∀ x ∈ range m, 0 ≤ f x ∧ f x ≤ b)
    (hg : ∀ y ∈ range m, 0 ≤ g y ∧ g y ≤ b)
    (hh : ∀ z ∈ range m, 0 ≤ h z ∧ h z ≤ b) :
    count m N f g h ≤ (∑ x ∈ range m, ((choices m N f g h x).card:ℝ)) * b^3 := by
  rw [count,sum_mul]
  apply sum_le_sum
  intro x hx
  apply (sum_le_sum fun y hy => one_term (N:=N) (hf x hx) (hg y hy) hh).trans_eq
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma extract {f g h : Signal} {N : ℕ} {δ : ℝ}
    (hm : 0 < m) (hV : 0 < V) (hM : 0 < M)
    (hf : ∀ x ∈ range m, 0 ≤ f x ∧ f x ≤ V/m)
    (hg : ∀ y ∈ range m, 0 ≤ g y ∧ g y ≤ V/m)
    (hh : ∀ z ∈ range m, 0 ≤ h z ∧ h z ≤ V/m)
    (hs : 2*M*V^3 ≤ δ*m) (hc : δ ≤ (m:ℝ) * count m N f g h) :
    Many M (fun x => 0 < f x ∧ Many M (good m N f g h x)) := by
  have h₀ : 0 < (m:ℝ) := by positivity
  have he := hc.trans (mul_le_mul_of_nonneg_left (count_bound hf hg hh) h₀.le)
  have ht : 2*M*m ≤ ∑ x ∈ range m, ((choices m N f g h x).card:ℝ) := by
    have h₁ := hs.trans (mul_le_mul_of_nonneg_right he h₀.le)
    apply le_of_mul_le_mul_right _ (show 0 < V^3 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁ h₀.le
    convert h₂ using 1 <;> field_simp
  have h := many_starts hM hm (Y:=choices m N f g h) (fun x _ =>
    (card_filter_le ..).trans_eq (card_range m)) ht
  apply h.mono
  intro x hx
  have hpos := hM.trans_le hx.2
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨(mem_filter.mp hy).2.1,_,hx.2,fun _ hy => (mem_filter.mp hy).2⟩

def Hit (L : Line) (σ : Side) (e : Edge) (v : ℕ) (R : ℝ) (x : ℕ) :=
  x ∈ Ioc 0 (8*v) ∧ marks σ R e (L.val x)

def AlignedStarts (L P Q : Line) (v d i j z : ℕ) (M R : ℝ) : Prop :=
  Many M fun x => Hit L .first (d*i,d*j) v R x ∧ Many M fun y =>
    Hit P .second (d*(z+i),d*(z+j)) v R y ∧
    ∃ w, x+y+w = 11*v ∧ Hit Q .first (d*z,d*(z+(j-i))) v R w

theorem Rows.extract {F G H : Finset Label} {L P Q : Line}
    {strong : Graph → Prop} {fits : Relation3}
    (A : Rows F G H k K t d v C V U R L P Q strong fits) (ha : Admits k K t C U)
    (hV : 0 < V) (hM : 0 < M) (hs : 2*M*V^3 ≤ signalBound k K * ((32*v:ℕ):ℝ)) :
    ∃ i j z, fits i j z ∧ AlignedStarts L P Q v d i j z M R := by
  obtain ⟨⟨⟨e,f⟩,⟨e',g⟩,⟨e'',h⟩⟩,hp,hc⟩ := A.common ha
  obtain ⟨⟨hf,hg,hh⟩,ha'⟩ := mem_aligned.mp hp
  obtain ⟨i,j,z,hij,he,he',he''⟩ := ha'.witness
  change e = _ at he
  change e' = _ at he'
  change e'' = _ at he''
  subst e e' e''
  have hv := A.vpos
  have hmany := Triple.extract (by positivity : 0 < 32*v) hV hM
    (f:=f) (g:=g) (h:=h)
    (fun x hx => ⟨(A.left.fourier _ hf).nn x hx,A.left.cap _ hf x hx⟩)
    (fun y hy => ⟨(A.middle.fourier _ hg).nn y hy,A.middle.cap _ hg y hy⟩)
    (fun w hw => ⟨(A.right.fourier _ hh).nn w hw,A.right.cap _ hh w hw⟩) hs hc
  refine ⟨i,j,z,hij,hmany.mono ?_⟩
  intro x hx
  have hx' := A.left.supports _ hf x hx.1
  refine ⟨hx',hx.2.mono ?_⟩
  rintro y ⟨_,hy,w,_,he,hw⟩
  have hy' := A.middle.supports _ hg y hy
  have hw' := A.right.supports _ hh w hw
  have ht := (mem_Ioc.mp hx'.1).2
  have hu := (mem_Ioc.mp hy'.1).2
  have hr := (mem_Ioc.mp hw'.1).2
  exact ⟨hy',w,he.eq_of_lt_of_lt (by omega) (by omega),hw'⟩

end
end Goldbach.Triple
