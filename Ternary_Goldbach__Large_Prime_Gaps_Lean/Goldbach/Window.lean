import Goldbach.Assembly

/-! # From prime counts in a clean window to consecutive isolated endpoints -/
namespace Goldbach
open Finset

inductive Side where
  | first
  | second
  deriving DecidableEq

def Side.atPos : Side → ℕ → ℕ → ℕ
  | .first,x,i => x+i
  | .second,x,i => x-i

def Side.base : Side → ℕ → Edge → ℕ
  | .first,x,e => x+e.1
  | .second,x,e => x-e.2

def Side.band : Side → ℝ → ℕ → Prop
  | .first => LeftBand
  | .second => RightBand

/-- Closed integer window of radius 2D around the start. -/
def inWindow (x D s : ℕ) : Prop := x ≤ s + 2*D ∧ s ≤ x + 2*D

def Clean (σ : Side) (x D : ℕ) (T : Finset ℕ) : Prop :=
  ∀ s, inWindow x D s → Nat.Prime s → ∃ i ∈ T, s = σ.atPos x i

def primesAt (σ : Side) (x : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter (fun i => Nat.Prime (σ.atPos x i))

variable {σ : Side} {S T : Finset ℕ} {d D x i : ℕ} {R X : ℝ}

lemma Side.band.ge (hb : σ.band X x) (hD : (D:ℝ) ≤ X/100) : D ≤ x := by
  apply (Nat.cast_le (α := ℝ)).mp
  have : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  cases σ <;> simp only [band,LeftBand,RightBand] at hb <;> linarith

lemma Side.congr (σ : Side) (hi : d ∣ i) (hix : i ≤ x) : σ.atPos x i ≡ x [MOD d] := by
  cases σ with
  | first => exact Nat.add_modEq_left_iff.mpr hi
  | second =>
    simp only [atPos]
    have h : x-i + i ≡ x-i [MOD d] := Nat.add_modEq_left_iff.mpr hi
    rw [Nat.sub_add_cancel hix] at h
    exact h.symm

lemma distance_bound {s n d : ℕ} (hs : s ≠ n) (hd : s ≡ n [MOD d]) :
    (d:ℝ) ≤ |(s:ℝ) - n| := by
  rcases lt_or_gt_of_ne hs with h | h
  · have hh : (s:ℝ) + d ≤ n := by exact_mod_cast hd.add_le_of_lt h
    linarith [neg_le_abs ((s:ℝ)-n)]
  have hh : (n:ℝ) + d ≤ s := by exact_mod_cast hd.symm.add_le_of_lt h
  linarith [le_abs_self ((s:ℝ)-n)]

lemma Clean.isolated (hclean : Clean σ x D T) (F : Frame S d D)
    (hT : T ⊆ S) (hd : d ≤ D) (hx : D ≤ x) (hr : R < d) (hi : i ∈ T) :
    Isolated (σ.atPos x i) R := by
  intro s hs hne
  apply hr.trans_le
  have hiD := F.bound _ (hT hi)
  by_cases hw : inWindow x D s
  · obtain ⟨j,hj,rfl⟩ := hclean s hw hs
    exact distance_bound hne ((σ.congr (F.multiple _ (hT hj)) ((F.bound _ (hT hj)).trans hx)).trans
      (σ.congr (F.multiple _ (hT hi)) (hiD.trans hx)).symm)
  have hfar : s+d ≤ σ.atPos x i ∨ σ.atPos x i + d ≤ s := by
    unfold inWindow at hw
    cases σ <;> simp only [Side.atPos] <;> omega
  rcases hfar with h | h
  · have hh : (s:ℝ)+d ≤ σ.atPos x i := by exact_mod_cast h
    linarith [neg_le_abs ((s:ℝ)-σ.atPos x i)]
  have hh : (σ.atPos x i:ℝ)+d ≤ s := by exact_mod_cast h
  linarith [le_abs_self ((s:ℝ)-σ.atPos x i)]

lemma first_two {V : Finset ℕ} (hV : 2 ≤ V.card) :
    ∃ a ∈ V, ∃ b ∈ V, a < b ∧ ∀ i ∈ V, a < i → b ≤ i := by
  have hv : V.Nonempty := card_pos.mp (by omega)
  let a := V.min' hv
  have ha : a ∈ V := min'_mem V hv
  have hne : (V.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem ha]; omega
  let b := (V.erase a).min' hne
  have hb : b ∈ V.erase a := min'_mem _ hne
  exact ⟨a,ha,b,(mem_erase.mp hb).2,V.min'_lt_of_mem_erase_min' hv hb,
    fun i hi h => min'_le _ i (mem_erase.mpr ⟨h.ne',hi⟩)⟩

/-- Specialization of the run selection in §6 when every prime is good.
The second row uses the larger offset as the lower endpoint. -/
theorem clean_pair (F : Frame S d D) (hT : T ⊆ S) (hx : D ≤ x) (hr : R < d)
    (hclean : Clean σ x D T) (hp : 2 ≤ (primesAt σ x T).card) :
    ∃ e ∈ edges T, Pair (σ.base x e) (width e) R := by
  obtain ⟨a,ha,b,hb,hab,hmin⟩ := first_two hp
  obtain ⟨ha,hpa⟩ := mem_filter.mp ha
  obtain ⟨hb,hpb⟩ := mem_filter.mp hb
  have he : (a,b) ∈ edges T := mem_edges.mpr ⟨ha,hb,hab⟩
  have hd : d ≤ D := le_trans (F.scale (edges_mono hT he)).1 (F.scale (edges_mono hT he)).2
  have haD := F.bound _ (hT ha)
  have hbD := F.bound _ (hT hb)
  have ia := hclean.isolated F hT hd hx hr ha
  have ib := hclean.isolated F hT hd hx hr hb
  have empty : ∀ s, σ.base x (a,b) < s → s < σ.base x (a,b) + width (a,b) → ¬Nat.Prime s := by
    intro s hs hs' ps
    have hw : inWindow x D s := by
      cases σ <;> simp only [inWindow,Side.base,width] at * <;> omega
    obtain ⟨i,hi,rfl⟩ := hclean _ hw ps
    have hiD := F.bound _ (hT hi)
    have hmid : a < i ∧ i < b := by
      cases σ <;> simp only [Side.base,Side.atPos,width] at hs hs' <;> omega
    exact hmid.2.not_ge (hmin i (mem_filter.mpr ⟨hi,ps⟩) hmid.1)
  refine ⟨(a,b),he,?_⟩
  cases σ with
  | first =>
    have eq : Side.first.base x (a,b) + width (a,b) = Side.first.atPos x b := by
      simp only [Side.base,Side.atPos,width]; omega
    exact ⟨⟨Frame.width_pos he,hpa,eq.symm ▸ hpb,empty⟩,ia,eq.symm ▸ ib⟩
  | second =>
    have eq : Side.second.base x (a,b) + width (a,b) = Side.second.atPos x a := by
      simp only [Side.base,Side.atPos,width]; omega
    exact ⟨⟨Frame.width_pos he,hpb,eq.symm ▸ hpa,empty⟩,ib,eq.symm ▸ ia⟩

end Goldbach
