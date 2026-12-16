import Goldbach.Power.Determinants
import Goldbach.Triple.Star

/-! # From the vector graph to three aligned pairs of integer positions -/
namespace Goldbach.Power
open Finset Triple
noncomputable section
open Classical

structure Route where
  u : ℕ
  z : ℕ
  g : ℕ
  deriving DecidableEq

def Positions (S : Finset ℕ) (e : Route) :=
  0 < e.g ∧ e.u ∈ S ∧ e.u + e.g ∈ S ∧ e.z ∈ S ∧ e.z + e.g ∈ S ∧
    e.z + e.u ∈ S ∧ e.z + e.u + e.g ∈ S

def Hits (k : ℕ) (S : Finset ℕ) (P : Graph) :=
  ∀ T ⊆ S, T.card = k → ∃ e ∈ edges T, P e.1 e.2

def Selection (k : ℕ) (S : Finset ℕ) (E : Finset Route) :=
  ∀ P Q R : Graph, Hits k S P → Hits k S Q → Hits k S R →
    ∃ e ∈ E, P e.u (e.u+e.g) ∧ Q (e.z+e.u) (e.z+e.u+e.g) ∧ R e.z (e.z+e.g)

variable {k m : ℕ} {S : Finset ℕ}

lemma Hits.on_list {P : Graph} (h : Hits k S P) (f : Fin k → ℕ) (hf : StrictMono f)
    (hs : ∀ i, f i ∈ S) : ∃ i j, i < j ∧ P (f i) (f j) := by
  have hc : (univ.image f).card = k := by rw [card_image_of_injective _ hf.injective]; simp
  obtain ⟨⟨u,v⟩,he,hp⟩ := h _ (image_subset_iff.mpr (fun i _ => hs i)) hc
  obtain ⟨hu,hv,hlt⟩ := mem_edges.mp he
  change u ∈ univ.image f at hu
  change v ∈ univ.image f at hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  exact ⟨i,j,hf.lt_iff_lt.mp hlt,hp⟩

lemma on_each (hm : 2 ≤ m) {P : Fin m → Prop} (h : ∀ i j, i < j → P i ∧ P j) :
    ∀ i, P i := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  intro i
  by_cases hi : i = a
  · subst i
    exact (h a b (Fin.mk_lt_mk.mpr (by decide))).1
  exact (h a i (lt_of_le_of_ne (show a ≤ i from Nat.zero_le i.val) (Ne.symm hi))).2

lemma both_rows (hm : 2 ≤ m) (hr : ramseySize (Fintype.card Bool) k ≤ m)
    {P Q : Graph} (hP : Hits k S P) (hQ : Hits k S Q)
    (f : Fin m → ℕ) (z : ℕ) (hf : StrictMono f)
    (hs : ∀ i j, i < j → (f i ∈ S ∧ z+f i ∈ S) ∧ (f j ∈ S ∧ z+f j ∈ S)) :
    ∃ i j, i < j ∧ P (f i) (f j) ∧ Q (z+f i) (z+f j) := by
  obtain ⟨g,hg,c,hc⟩ := pair_ramsey hr (fun i j => decide (P (f i) (f j)))
  obtain ⟨i,j,hij,hp⟩ := hP.on_list (fun i => f (g i)) (hf.comp hg)
    (fun i => (on_each hm hs (g i)).1)
  have ht := (hc i j hij).symm.trans (decide_eq_true hp)
  obtain ⟨l,r,hlr,hq⟩ := hQ.on_list (fun i => z + f (g i))
    (fun _ _ h => Nat.add_lt_add_left (hf (hg h)) _) (fun i => (on_each hm hs (g i)).2)
  exact ⟨g l,g r,hg hlr,of_decide_eq_true ((hc l r hlr).trans ht),hq⟩

variable {ι : Type} {V : Finset (Vec ι)} {E : Finset (Link ι)}

def route (f : Vec ι → ℕ) (e : Link ι) : Route := ⟨f e.u,f e.z,f e.h⟩

def points (e : Link ι) : Finset (Vec ι) :=
  {e.z,e.u,e.h,e.z+e.h,e.u+e.h,e.z+e.u,e.z+e.u+e.h}

def offsets (V : Finset (Vec ι)) (E : Finset (Link ι)) :=
  insert 0 (V ∪ E.biUnion points)

def directions (E : Finset (Link ι)) := E.image Link.h

def differences (W : Finset (Vec ι)) := (W ×ˢ W).image (fun p => p.1 - p.2)

lemma in_diff {W : Finset (Vec ι)} {v w : Vec ι} (hv : v ∈ W) (hw : w ∈ W) :
    v-w ∈ differences W := mem_image.mpr ⟨(v,w),mem_product.mpr ⟨hv,hw⟩,rfl⟩

lemma point_mem {e : Link ι} (he : e ∈ E) {x : Vec ι} (hx : x ∈ points e) :
    x ∈ offsets V E := mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨e,he,hx⟩))

lemma in_dirs {e : Link ι} (he : e ∈ E) : e.h ∈ directions E := mem_image_of_mem _ he

lemma dir_mem {v : Vec ι} (h : v ∈ directions E) : v ∈ offsets V E := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact point_mem he (by simp [points])

lemma zero_mem : (0 : Vec ι) ∈ offsets V E := mem_insert_self ..

variable [LinearOrder ι] (P : Pattern V E k m)
include P

lemma bright_offsets (v : Vec ι) (hv : v ∈ offsets V E) : v = 0 ∨ Bright v := by
  have vert (w : Vec ι) (hw : w ∈ V) := (P.vertex w hw).imp_right Leading.bright
  rcases mem_insert.mp hv with he|hv
  · exact Or.inl he
  rcases mem_union.mp hv with h|h
  · exact vert v h
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp h
  obtain ⟨hu,i,hi,_⟩ := P.dir e he
  have hz := vert _ (P.ends e he).1
  have hh := Leading.bright (show Leading e.h from ⟨i,hi⟩)
  have hzu : Bright (e.z+e.u) := hz.elim (fun h => by simpa [h] using hu.bright)
    (fun h => h.add hu.bright)
  simp only [points,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hz
  · exact Or.inr hu.bright
  · exact Or.inr hh
  · exact vert _ (P.ends e he).2
  · exact Or.inr (hu.bright.add hh)
  · exact Or.inr hzu
  exact Or.inr (hzu.add hh)

lemma lead_dirs (v : Vec ι) (hv : v ∈ directions E) : Leading v := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  obtain ⟨i,hi,_⟩ := (P.dir e he).top
  exact ⟨i,hi⟩

lemma select_routes (hm : 2 ≤ m) (hr : ramseySize (Fintype.card Bool) k ≤ m)
    (f : Vec ι → ℕ) (hv : ∀ v ∈ V, f v ∈ S)
    (he : ∀ e ∈ E, Positions S (route f e) ∧ f (e.z+e.h) = f e.z + f e.h ∧
      f (e.u+e.h) = f e.u + f e.h) :
    Selection k S (E.image (route f)) := by
  intro L M R hL hM hR
  let blue (e : Link ι) := R (f e.z) (f e.z + f e.h)
  rcases P.select blue with ⟨g,hg,hred⟩|⟨z,g,hblue⟩
  · have hmono : StrictMono (fun i => f (g i)) := by
      intro i j hij
      obtain ⟨e,hm,_,ha,hb⟩ := hred i j hij
      dsimp
      rw [←ha,←hb,(he e hm).2.1]
      exact Nat.lt_add_of_pos_right (he e hm).1.1
    obtain ⟨i,j,hij,h⟩ := hR.on_list _ hmono (fun i => hv _ (hg i))
    obtain ⟨e,hm,hno,ha,hb⟩ := hred i j hij
    rw [←ha,←hb,(he e hm).2.1] at h
    exact (hno h).elim
  have hon (i j : Fin m) (hij : i < j) :
      f (g i) < f (g j) ∧ (f (g i) ∈ S ∧ f z+f (g i) ∈ S) ∧
        (f (g j) ∈ S ∧ f z+f (g j) ∈ S) := by
    obtain ⟨e,hm,_,hz,ha,hb⟩ := hblue i j hij
    rw [←ha,←hb,←hz,(he e hm).2.2,←add_assoc]
    obtain ⟨hpos,h₁,h₂,_,_,h₃,h₄⟩ := (he e hm).1
    exact ⟨Nat.lt_add_of_pos_right hpos,⟨h₁,h₃⟩,h₂,h₄⟩
  obtain ⟨i,j,hij,hl,hn⟩ := both_rows hm hr hL hM (fun i => f (g i)) (f z)
    (fun _ _ h => (hon _ _ h).1) (fun _ _ h => (hon _ _ h).2)
  obtain ⟨e,hmem,hh,hz,ha,hb⟩ := hblue i j hij
  rw [←ha,←hb,(he e hmem).2.2] at hl hn
  rw [←hz,←add_assoc] at hn
  exact ⟨route f e,mem_image_of_mem _ hmem,hl,hn,hh⟩

end
end Goldbach.Power
