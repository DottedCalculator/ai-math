import Goldbach.Weights.Neighbourhood
import Goldbach.Sieve

/-! # Affine progressions for the prescribed and reflected rows -/
namespace Goldbach.Weights
open Finset
noncomputable section

def start (a Q : ℕ) (h : 0 < Q) : Line := ⟨a%Q + 2*Q,Q,h⟩

def atIndex (L : Line) (R i : ℕ) : Line := ⟨L.A+i-R,L.Q,L.pos⟩

def index (σ : Side) (D : ℕ) (i : ℕ) := σ.atPos (2*D) i

def required (σ : Side) (D : ℕ) (T : Finset ℕ) := T.image (index σ D)

def rejected (σ : Side) (L : Line) (D : ℕ) (T : Finset ℕ) :=
  sites L (2*D) \ required σ D T

def baseFrac : Side → ℝ
  | .first => 1/5
  | .second => 1/3

def beginAt (σ : Side) (X : ℝ) (Q : ℕ) := ⌊baseFrac σ * X/Q⌋₊
def endAt (σ : Side) (X : ℝ) (Q : ℕ) := ⌊(baseFrac σ + 1/100) * X/Q⌋₊

variable {σ : Side} {X : ℝ} {S T : Finset ℕ} {a d D Q R j i t p : ℕ} {L : Line}

/-- The analytic row only uses the interval, the common divisor of the
offsets, and separation modulo primes not already in the wheel. -/
structure RowFrame (S : Finset ℕ) (d D Q : ℕ) : Prop where
  bound : ∀ i ∈ S, i ≤ D
  multiple : ∀ i ∈ S, d ∣ i
  factors : ∀ e ∈ edges S, ∀ p : ℕ, p.Prime → p ∣ width e → p ∣ Q

lemma RowFrame.of_frame (F : Frame S d D) (hd : D ∣ Q) : RowFrame S d D Q :=
  ⟨F.bound,F.multiple,fun e he _ _ h => (h.trans (F.divides e he)).trans hd⟩

lemma atIndex_eq (hl : R ≤ L.A) (i t : ℕ) :
    (atIndex L R i).val t + R = L.val t + i := by
  simp only [Line.val,atIndex]; omega

lemma atIndex_site (hl : R ≤ L.A) (i t : ℕ) :
    (atIndex L R i).val t = site L R i t := by
  unfold site
  have := atIndex_eq hl i t
  omega

lemma index_bound (σ : Side) (hi : i ≤ D) : index σ D i ≤ 4*D := by
  cases σ <;> simp only [index,Side.atPos] <;> omega

lemma index_eq (σ : Side) (h : 2*D ≤ L.A) (hi : i ≤ D) (t : ℕ) :
    (atIndex L (2*D) (index σ D i)).val t = σ.atPos (L.val t) i := by
  cases σ <;> simp only [index,atIndex,Line.val,Side.atPos] <;> omega

lemma index_inj (σ : Side) (F : RowFrame S d D Q) (hT : T ⊆ S) :
    Set.InjOn (index σ D) T := by
  intro i hi j hj h
  have h1 := F.bound i (hT hi)
  have h2 := F.bound j (hT hj)
  cases σ <;> simp only [index, Side.atPos] at h <;> omega

lemma start_residue (a : ℕ) (h : 0 < Q) (i : ℕ) : (start a Q h).val i ≡ a [MOD Q] := by
  have hm : a%Q+2*Q ≡ a%Q [MOD Q] := Nat.add_modEq_left_iff.mpr (dvd_mul_left ..)
  exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right Q i)).trans (hm.trans (Nat.mod_modEq ..))

lemma rejected_card {J : ℕ} (σ : Side) (T : Finset ℕ) (h : 0 < Q)
    (hd : D ≤ Q) (hs : Sparse D Q a J) :
    (rejected σ (start a Q h) D T).card ≤ J := by
  let L := start a Q h
  let x := L.val 0
  have hx : 2*D ≤ x := by simp only [x,L,start,Line.val]; omega
  apply (card_le_card (show rejected σ L D T ⊆ sites L (2*D) from sdiff_subset)).trans
  apply le_trans _ (hs x hx (start_residue a h _))
  apply card_le_card_of_injOn (fun i => site L (2*D) i 0)
  · intro i hi
    have hu := width_sites hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,(site_units hx hu).mp hi⟩
    change x-2*D ≤ x+i-2*D ∧ x+i-2*D ≤ x+2*D
    omega
  intro i _ j _ he
  change x+i-2*D = x+j-2*D at he
  omega

lemma required_unit (hq : 0 < Q) (hD : D ≤ Q) (F : RowFrame S d D Q) (hT : T ⊆ S)
    (ha : Allowed σ Q a T) (hi : i ∈ required σ D T) :
    (atIndex (start a Q hq) (2*D) i).A.Coprime Q := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  have huD := F.bound _ (hT hu)
  have hA : 2*D ≤ (start a Q hq).A := by simp only [start]; omega
  have hh := index_eq σ hA huD 0
  simp only [Line.val,mul_zero,add_zero] at hh
  rw [hh,Nat.coprime_comm]
  apply Nat.coprime_of_dvd
  intro p hp hd
  have hm := (start_residue a hq 0).of_dvd hd
  simp only [Line.val,mul_zero,add_zero] at hm
  have hno := ha p hp hd u hu
  cases σ with
  | first => exact fun he => hno (((hm.add_right u).dvd_iff dvd_rfl).mp he)
  | second =>
    intro he
    exact hno (hm.symm.trans ((Nat.modEq_iff_dvd' (by omega : u ≤ (start a Q hq).A)).mpr he).symm)

lemma offsets_injective (F : RowFrame S d D Q) (hT : T ⊆ S) (hpr : p.Prime) (hp : ¬p ∣ Q)
    (hi : i ∈ T) (hj : j ∈ T) (he : i ≡ j [MOD p]) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hp (F.factors (i,j) (mem_edges.mpr ⟨hT hi,hT hj,h⟩) p hpr he.dvd')).elim
  · exact h
  exact (hp (F.factors (j,i) (mem_edges.mpr ⟨hT hj,hT hi,h⟩) p hpr he.symm.dvd')).elim

lemma required_separated (F : RowFrame S d D Q) (hT : T ⊆ S) (hpr : p.Prime) (hp : ¬p ∣ Q)
    (hi : i ∈ required σ D T) (hj : j ∈ required σ D T) (he : i ≡ j [MOD p]) :
    i = j := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  apply congrArg
  apply offsets_injective F hT hpr hp hu hv
  cases σ with
  | first => exact Nat.ModEq.add_left_cancel' (2*D) he
  | second =>
    have huD := F.bound _ (hT hu)
    have hvD := F.bound _ (hT hv)
    change 2*D-u ≡ 2*D-v [MOD p] at he
    have hh := he.add_right (u+v)
    rw [show 2*D-u+(u+v) = 2*D+v by omega,
      show 2*D-v+(u+v) = 2*D+u by omega] at hh
    exact (Nat.ModEq.add_left_cancel' _ hh).symm

lemma row_separated {P B : Finset ℕ} (σ : Side) (L : Line) (F : RowFrame S d D Q)
    (hT : T ⊆ S) (hpr : Primes P) (hp : ∀ p ∈ P, ¬p ∣ Q) (hb : ∀ p ∈ B, 4*D < p) :
    Separated P ((required σ D T ×ˢ P) ∪ (rejected σ L D T ×ˢ B)) := by
  intro p hm i j hi hj he
  have hu (a : ℕ) (ha : (a,p) ∈ (required σ D T ×ˢ P) ∪ (rejected σ L D T ×ˢ B)) :
      a ≤ 4*D := by
    rcases mem_union.mp ha with h|h
    · obtain ⟨t,ht,h₁⟩ := mem_image.mp (mem_product.mp h).1
      change index σ D t = a at h₁
      exact h₁ ▸ index_bound σ (F.bound _ (hT ht))
    have := width_sites (mem_sdiff.mp (mem_product.mp h).1).1
    change a ≤ _
    change a ≤ 2*(2*D) at this
    omega
  by_cases h : p ∈ B
  · exact he.eq_of_lt_of_lt ((hu _ hi).trans_lt (hb _ h)) ((hu _ hj).trans_lt (hb _ h))
  have hh (a : ℕ) (ha : (a,p) ∈ (required σ D T ×ˢ P) ∪ (rejected σ L D T ×ˢ B)) :
      a ∈ required σ D T := (mem_product.mp
        ((mem_union.mp ha).resolve_right (fun h' => h (mem_product.mp h').2))).1
  exact required_separated F hT (hpr _ hm) (hp _ hm) (hh _ hi) (hh _ hj) he

lemma base_low (σ : Side) : 1/5 ≤ baseFrac σ := by cases σ <;> norm_num [baseFrac]
lemma base_high (σ : Side) : baseFrac σ ≤ 1/3 := by cases σ <;> norm_num [baseFrac]

lemma row_interval (σ : Side) (hq : 0 < Q) (hX : 0 < X) (hu : (Q:ℝ) ≤ X/1000) :
    X/(200*Q) ≤ ((endAt σ X Q:ℝ) - beginAt σ X Q) ∧ beginAt σ X Q ≤ endAt σ X Q := by
  have hp : 0 < (Q:ℝ) := by positivity
  have hf : 0 < baseFrac σ := by linarith [base_low σ]
  have h1 := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ baseFrac σ*X/Q))
  have h2 := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((baseFrac σ+1/100)*X/Q))
  have hh : X/(200*Q) ≤ ((endAt σ X Q:ℝ) - beginAt σ X Q) := by
    rw [div_le_iff₀ (by positivity)]
    unfold endAt beginAt
    linarith
  exact ⟨hh,Nat.cast_le.mp (sub_nonneg.mp ((by positivity : 0 ≤ X/(200*Q)).trans hh))⟩

lemma row_band (hq : 0 < Q) (a : ℕ) (hX : 0 < X) (hu : (Q:ℝ) ≤ X/1000)
    (ht : t ∈ Ioc (beginAt σ X Q) (endAt σ X Q)) : σ.band X ((start a Q hq).val t) := by
  have hp : 0 < (Q:ℝ) := by positivity
  have hf : 0 < baseFrac σ := by linarith [base_low σ]
  obtain ⟨hl,hh⟩ := mem_Ioc.mp ht
  have hb := (div_lt_iff₀ hp).mp ((Nat.floor_lt (by positivity :
    0 ≤ baseFrac σ * X / Q)).mp hl)
  have he := (le_div_iff₀ hp).mp ((Nat.le_floor_iff (by positivity :
    0 ≤ (baseFrac σ + 1/100) * X / Q)).mp hh)
  have ha : ((a%Q:ℕ):ℝ) < Q := by exact_mod_cast Nat.mod_lt a hq
  cases σ <;> simp only [Side.band,LeftBand,RightBand,Line.val,start,baseFrac] at * <;>
    push_cast <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (a%Q)]

lemma row_sites_size (hX : 0 < X) (hu : (D:ℝ) ≤ X/1000) (ht : σ.band X (L.val t))
    (hi : i ≤ 4*D) (hA : 2*D ≤ L.A) :
    X/10 ≤ (site L (2*D) i t:ℝ) ∧ (site L (2*D) i t:ℝ) ≤ X := by
  have hb : 2*D ≤ L.val t+i := by unfold Line.val; omega
  have hi' : (i:ℝ) ≤ 4*D := by exact_mod_cast hi
  rw [site,Nat.cast_sub hb,Nat.cast_add]
  cases σ <;> simp only [Side.band,LeftBand,RightBand] at ht <;> push_cast <;>
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) D]


lemma start_margin (a : ℕ) (hq : 0 < Q) (hD : D ≤ Q) : 2*D ≤ (start a Q hq).A := by
  simp only [start]; omega

lemma bottom_site (σ : Side) (a : ℕ) (hq : 0 < Q) (hD : D ≤ Q)
    (hX : 0 < X) (hu : (Q:ℝ) ≤ X/1000) (i : ℕ) :
    X/10 ≤ ((atIndex (start a Q hq) (2*D) i).val (beginAt σ X Q):ℝ) := by
  have hp : 0 < (Q:ℝ) := by positivity
  have hf := base_low σ
  have he := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (baseFrac σ * X / Q))
  have hd : (D:ℝ) ≤ Q := by exact_mod_cast hD
  simp only [atIndex,Line.val,start,beginAt]
  rw [Nat.cast_add,Nat.cast_sub (by omega : 2*D ≤ a%Q + 2*Q + i)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hf hX.le,Nat.cast_nonneg (α:=ℝ) (a%Q),Nat.cast_nonneg (α:=ℝ) i]

lemma top_site (σ : Side) (a : ℕ) (hq : 0 < Q) (hD : D ≤ Q) (hX : 0 < X)
    (hu : (Q:ℝ) ≤ X/1000) (hi : i ≤ 4*D) :
    ((atIndex (start a Q hq) (2*D) i).val (endAt σ X Q):ℝ) ≤ X := by
  have hi0 : 0 < X/(200*Q) := by positivity
  have hb := (row_interval σ hq hX hu).1
  have he : beginAt σ X Q < endAt σ X Q :=
    Nat.cast_lt.mp (sub_pos.mp (hi0.trans_le hb))
  have ht := row_band hq a hX hu (Finset.mem_Ioc.mpr ⟨he,le_rfl⟩)
  rw [atIndex_site (start_margin a hq hD)]
  exact (row_sites_size hX ((Nat.cast_le.mpr hD).trans hu) ht hi (start_margin a hq hD)).2

lemma bad_site {σ : Side} (ht : 2*D ≤ L.val t) (hb : L.Q + 2*D < L.val t)
    (F : RowFrame S d D Q) (hT : T ⊆ S) (ha : 2*D ≤ L.A)
    (h : ¬ Clean σ (L.val t) D T) :
    ∃ i ∈ rejected σ L D T, Nat.Prime (site L (2*D) i t) := by
  unfold Clean at h
  push Not at h
  obtain ⟨s,hw,hs,hno⟩ := h
  obtain ⟨hl,hu⟩ := hw
  obtain ⟨i,hi,he⟩ := mem_sites_of_prime ht hl hu (by omega) hs
  refine ⟨i,mem_sdiff.mpr ⟨hi,?_⟩,he ▸ hs⟩
  intro hm
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
  rw [← atIndex_site ha,index_eq σ ha (F.bound _ (hT hu))] at he
  exact hno u hu he

end
end Goldbach.Weights
