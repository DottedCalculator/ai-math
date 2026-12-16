import Goldbach.Power.Blocks
import Goldbach.Ramsey

/-! # Ramsey selection for the three rows

Each pair of new blocks contains a copy of the old graph. The extra
coordinate distinguishes edges out of the new origin from the old edges.
-/
namespace Goldbach.Power
open Finset
noncomputable section
open Classical

lemma pair_ramsey {β : Type} [Fintype β] [Nonempty β] {n m : ℕ}
    (hn : ramseySize (Fintype.card β) m ≤ n) (col : Fin n → Fin n → β) :
    ∃ f : Fin m → Fin n, StrictMono f ∧ ∃ c, ∀ i j, i < j → col (f i) (f j) = c := by
  let read (x y : ℕ) := if hx : x < n then
    if hy : y < n then col ⟨x,hx⟩ ⟨y,hy⟩ else Classical.arbitrary β else Classical.arbitrary β
  obtain ⟨T,hT,ht,c,hc⟩ := monochromatic (fun e => read e.1 e.2) m (range n)
    (by rwa [card_range])
  let f := T.orderEmbOfFin ht
  have hf (i : Fin m) : f i ∈ T := orderEmbOfFin_mem _ _ _
  have hb (i : Fin m) : f i < n := mem_range.mp (hT (hf i))
  refine ⟨fun i => ⟨f i,hb i⟩,fun _ _ h => f.strictMono h,c,?_⟩
  intro i j hij
  have hh := hc (f i,f j) (mem_edges.mpr ⟨hf i,hf j,f.strictMono hij⟩)
  simpa [read,hb] using hh

variable {ι : Type} {k m n : ℕ}

def Red (V : Finset (Vec ι)) (E : Finset (Link ι)) (blue : Link ι → Prop) (k : ℕ) :=
  ∃ f : Fin k → Vec ι, (∀ i, f i ∈ V) ∧ ∀ i j, i < j →
    ∃ e ∈ E, ¬blue e ∧ e.z = f i ∧ e.z + e.h = f j

def Star (E : Finset (Link ι)) (blue : Link ι → Prop) (m : ℕ) :=
  ∃ z : Vec ι, ∃ f : Fin m → Vec ι, ∀ i j, i < j →
    ∃ e ∈ E, blue e ∧ e.z = z ∧ e.u = f i ∧ e.u + e.h = f j

structure Pattern [LinearOrder ι] (V : Finset (Vec ι)) (E : Finset (Link ι)) (k m : ℕ) : Prop where
  vertex : ∀ v ∈ V, v = 0 ∨ Leading v
  ends : ∀ e ∈ E, e.z ∈ V ∧ e.z + e.h ∈ V
  dir : ∀ e ∈ E, Direction e
  unique : ∀ e ∈ E, ∀ e' ∈ E, e.h = e'.h → e = e'
  select : ∀ blue, Red V E blue k ∨ Star E blue m

def liftV (a b : Fin n) (x : Vec ι) := diff a b (pad 1 x)
def linear (a b : Fin n) (x : Vec ι) := diff a b (pad 0 x)
def copy (a b : Fin n) (e : Link ι) : Link (Block n ι) :=
  ⟨liftV a b e.z,linear a b e.u,linear a b e.h⟩
def spoke (a b : Fin n) (x : Vec ι) : Link (Block n ι) :=
  ⟨0,place a (pad 1 x),liftV a b x⟩

lemma lift_add (a b : Fin n) (x y : Vec ι) :
    liftV a b (x+y) = liftV a b x + linear a b y := by
  rw [liftV,pad_add,diff_add]; rfl

lemma linear_add (a b : Fin n) (x y : Vec ι) :
    linear a b (x+y) = linear a b x + linear a b y := by
  rw [linear,pad_add,diff_add]; rfl

def blockPairs (n : ℕ) := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)

def nextV (n : ℕ) (V : Finset (Vec ι)) :=
  insert 0 ((blockPairs n).biUnion fun p => V.image (liftV p.1 p.2))
def nextE (n : ℕ) (V : Finset (Vec ι)) (E : Finset (Link ι)) :=
  (blockPairs n).biUnion fun p => E.image (copy p.1 p.2) ∪ V.image (spoke p.1 p.2)

variable {V : Finset (Vec ι)} {E : Finset (Link ι)} {a b : Fin n}

lemma lift_mem (hab : a < b) {x : Vec ι} (hx : x ∈ V) : liftV a b x ∈ nextV n V :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hab⟩,
    mem_image_of_mem _ hx⟩)

lemma copy_mem (hab : a < b) {e : Link ι} (he : e ∈ E) : copy a b e ∈ nextE n V E :=
  mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hab⟩,
    mem_union_left _ (mem_image_of_mem _ he)⟩

lemma spoke_mem (hab : a < b) {x : Vec ι} (hx : x ∈ V) : spoke a b x ∈ nextE n V E :=
  mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hab⟩,
    mem_union_right _ (mem_image_of_mem _ hx)⟩

lemma cases_next {e : Link (Block n ι)} (he : e ∈ nextE n V E) :
    ∃ a b : Fin n, a < b ∧ ((∃ f ∈ E, copy a b f = e) ∨ (∃ x ∈ V, spoke a b x = e)) := by
  obtain ⟨⟨a,b⟩,hp,h⟩ := mem_biUnion.mp he
  exact ⟨a,b,(mem_filter.mp hp).2,by simpa only [mem_union,mem_image] using h⟩

variable [LinearOrder ι] (P : Pattern V E k m)
include P

lemma next_unique (e : Link (Block n ι)) (he : e ∈ nextE n V E)
    (f : Link (Block n ι)) (hf : f ∈ nextE n V E) (heq : e.h = f.h) : e = f := by
  obtain ⟨i,j,hij,h⟩ := cases_next he
  obtain ⟨l,s,hls,h'⟩ := cases_next hf
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · obtain ⟨r,hr,_⟩ := (P.dir x hx).top
    have hl : Leading (pad 0 x.h) := ⟨_,pad_top hr _⟩
    rcases h' with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
    · obtain ⟨rfl,rfl,hxy⟩ := diff_inj hij hls hl heq
      rw [P.unique _ hx _ hy (pad_inj hxy)]
    · have h := congrFun (diff_inj hij hls hl heq).2.2 ⊥
      exact (zero_ne_one (α:=ℤ) h).elim
  · have hl := padded (P.vertex x hx)
    rcases h' with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
    · have h := congrFun (diff_inj hij hls hl heq).2.2 ⊥
      exact (one_ne_zero (α:=ℤ) h).elim
    · obtain ⟨rfl,rfl,hxy⟩ := diff_inj hij hls hl heq
      rw [pad_inj hxy]

lemma next_dir (e : Link (Block n ι)) (he : e ∈ nextE n V E) : Direction e := by
  obtain ⟨i,j,hij,h⟩ := cases_next he
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · obtain ⟨⟨l,hl⟩,r,hr,hz,hu⟩ := P.dir x hx
    exact ⟨diff_leading hij ⟨_,pad_top hl _⟩,_,diff_top hij (pad_top hr _),
      diff_lower hij (pad_below hz _),diff_lower hij (pad_below hu _)⟩
  obtain ⟨r,hr⟩ := padded (P.vertex x hx)
  exact ⟨⟨_,place_top hr _⟩,_,diff_top hij hr,fun _ _ => rfl,place_lower hij _ _⟩


lemma next_select (hm : 2 ≤ m) (hn : ramseySize (Fintype.card (↥V → Bool)) m ≤ n)
    (blue : Link (Block n ι) → Prop) :
    Red (nextV n V) (nextE n V E) blue (k+1) ∨ Star (nextE n V E) blue m := by
  let col (a b : Fin n) (x : V) := decide (blue (spoke a b x.val))
  obtain ⟨f,hf,c,hc⟩ := pair_ramsey hn col
  by_cases h : ∃ x : V, c x = true
  · obtain ⟨x,hx⟩ := h
    right
    refine ⟨0,fun i => place (f i) (pad 1 x.val),?_⟩
    intro i j hij
    refine ⟨_,spoke_mem (hf hij) x.property,of_decide_eq_true
      ((congrFun (hc i j hij) x).trans hx),rfl,rfl,?_⟩
    simp [spoke,liftV,diff]
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i < j := by exact Fin.mk_lt_mk.mpr (by decide)
  have hab := hf hij
  have hs (x : Vec ι) (hx : x ∈ V) : ¬blue (spoke (f i) (f j) x) := by
    intro hx'
    exact h ⟨⟨x,hx⟩,(congrFun (hc i j hij) ⟨x,hx⟩).symm.trans (decide_eq_true hx')⟩
  rcases P.select (fun e => blue (copy (f i) (f j) e)) with ⟨g,hg,hred⟩|⟨z,g,hblue⟩
  · left
    refine ⟨Fin.cases 0 (fun l => liftV (f i) (f j) (g l)),?_,?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact mem_insert_self ..
      | succ l => exact lift_mem hab (hg l)
    intro l s hls
    cases s using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hls).elim
    | succ s =>
      cases l using Fin.cases with
      | zero =>
        refine ⟨_,spoke_mem hab (hg s),hs _ (hg s),rfl,?_⟩
        simp [spoke]
      | succ l =>
        obtain ⟨e,he,hb,h₁,h₂⟩ := hred l s (Fin.succ_lt_succ_iff.mp hls)
        exact ⟨_,copy_mem hab he,hb,congrArg (liftV (f i) (f j)) h₁,
          (lift_add _ _ _ _).symm.trans (congrArg (liftV (f i) (f j)) h₂)⟩
  right
  refine ⟨liftV (f i) (f j) z,fun l => linear (f i) (f j) (g l),?_⟩
  intro l s hls
  obtain ⟨e,he,hb,h₀,h₁,h₂⟩ := hblue l s hls
  exact ⟨_,copy_mem hab he,hb,congrArg (liftV (f i) (f j)) h₀,congrArg (linear (f i) (f j)) h₁,
    (linear_add _ _ _ _).symm.trans (congrArg (linear (f i) (f j)) h₂)⟩

lemma grow (hm : 2 ≤ m) (hn : ramseySize (Fintype.card (↥V → Bool)) m ≤ n) :
    Pattern (nextV n V) (nextE n V E) (k+1) m := by
  refine ⟨?_,?_,next_dir P,next_unique P,next_select P hm hn⟩
  · intro v hv
    rcases mem_insert.mp hv with he|hv
    · exact Or.inl he
    obtain ⟨⟨i,j⟩,hp,h⟩ := mem_biUnion.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact Or.inr (diff_leading (mem_filter.mp hp).2 (padded (P.vertex x hx)))
  intro e he
  obtain ⟨i,j,hij,h⟩ := cases_next he
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · obtain ⟨h₁,h₂⟩ := P.ends x hx
    refine ⟨lift_mem hij h₁,?_⟩
    simpa only [lift_add,copy] using lift_mem hij h₂
  exact ⟨mem_insert_self ..,by simpa only [spoke,zero_add] using lift_mem hij hx⟩

lemma grow_exists (hm : 2 ≤ m) :
    ∃ r : ℕ, Pattern (nextV r V) (nextE r V E) (k+1) m :=
  ⟨_,grow P hm le_rfl⟩

omit P in
theorem pattern (hk : 1 ≤ k) (hm : 2 ≤ m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι)
      (V : Finset (Vec ι)) (E : Finset (Link ι)), Pattern V E k m := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨Fin 1,inferInstance,inferInstance,{0},∅,?_,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · simp
    · exact fun _ => Or.inl ⟨fun _ => 0,fun _ => mem_singleton_self _,fun i j hij => by omega⟩
  | succ l _ ih =>
    obtain ⟨τ,ft,ord,A,B,H⟩ := ih
    obtain ⟨r,hr⟩ := grow_exists H hm
    let : Fintype (WithBot τ) := inferInstanceAs (Fintype (Option τ))
    let : Fintype (Block r τ) := Fintype.ofEquiv (Fin r × WithBot τ) toLex
    exact ⟨Block r τ,inferInstance,inferInstance,_,_,hr⟩

end
end Goldbach.Power
