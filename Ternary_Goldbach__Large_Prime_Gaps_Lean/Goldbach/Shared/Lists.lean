import Goldbach.Shared.Probability
import Goldbach.Shared.Pool

/-! # Preselecting disjoint first pairs

The entries are indexed by any finite type and their lengths may repeat.
Independent choices from the fixed pools give two errors. Two pairs can
meet, or one target can have too many failed entries.
-/
namespace Goldbach.Shared
open Finset
noncomputable section

def ends (p g : ℕ) : Finset ℕ := {p,p+g}

variable {X c M w : ℝ} {g : ℕ}

lemma Pool.contact (U : Pool X c M w g) (p h : ℕ) :
    (U.μ.restrict (fun i => ¬Disjoint (ends p h) (ends (i+U.offset) g))).total ≤ 4*w := by
  classical
  let T := U.μ.carrier.filter (fun i => ¬Disjoint (ends p h) (ends (i+U.offset) g))
  let F : Finset ℕ := {p,p+h,p-g,p+h-g}
  have hsub : T.image (· + U.offset) ⊆ F := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have hi' := (mem_filter.mp hi).2
    rw [disjoint_left] at hi'
    push Not at hi'
    obtain ⟨a,h₁,h₂⟩ := hi'
    simp only [ends,F,mem_insert,mem_singleton] at h₁ h₂ ⊢
    omega
  have ht : T.card ≤ 4 := by
    have hT := card_le_card hsub
    rw [card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)] at hT
    apply hT.trans
    unfold F
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
  have hw := U.cap_pos.trans_le U.small
  rw [Mass.restrict_total,←sum_filter]
  calc
    _ ≤ ∑ _ ∈ T, w := sum_le_sum fun i hi => (U.atoms _ (mem_filter.mp hi).1).trans U.small
    _ = (T.card:ℝ)*w := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hw.le

variable {ι : Type} [Fintype ι] {lengths : ι → ℕ} (U : ∀ i, Pool X c M w (lengths i))

def draws : Distribution ι := ⟨fun i => (U i).μ,fun i => (U i).prob⟩
def starts (f : ι → ℕ) := fun i => f i + (U i).offset

def clashing (i j : ι) (f : ι → ℕ) :=
  i ≠ j ∧ ¬Disjoint (ends (starts U f i) (lengths i)) (ends (starts U f j) (lengths j))

def misses (N : ℕ) (i : ι) (x : ℕ) :=
  ¬ Complete X c M (lengths i) N (x + (U i).offset)

def too_many (T : Finset ℕ) (a : ℕ) (f : ι → ℕ) :=
  ∃ N ∈ T, ∃ S : Finset ι, S.card = a ∧ ∀ i ∈ S, misses U N i (f i)

omit [Fintype ι] in
lemma single_probability (i : ι) {x : ℕ} (h : x ∈ (U i).μ.carrier) :
    (((draws U).μ i).restrict (· = x)).total = (U i).μ.w x := by
  classical
  rw [Mass.restrict_total]
  simp [draws,h]

lemma clash_bound (hw : 0 ≤ w) (i j : ι) :
    (draws U).chance (clashing U i j) ≤ 4*w := by
  classical
  by_cases he : i = j
  · have : (draws U).chance (clashing U i j) = 0 := by
      simp [Distribution.chance,clashing,he]
    rw [this]; positivity
  let Q := fun x y => ¬Disjoint (ends (x+(U i).offset) (lengths i))
    (ends (y+(U j).offset) (lengths j))
  have cover : ∀ f ∈ (draws U).space, clashing U i j f → ∃ x ∈ (U i).μ.carrier,
      f i = x ∧ Q x (f j) :=
    fun f hf h => ⟨f i,(draws U).support hf i,rfl,h.2⟩
  apply ((draws U).union_le (U i).μ.carrier
    (fun x f => f i = x ∧ Q x (f j)) cover).trans
  calc
    _ ≤ ∑ x ∈ (U i).μ.carrier, (U i).μ.w x * (4*w) := by
      apply sum_le_sum
      intro x hx
      rw [(draws U).pair he (· = x) (Q x),single_probability U i hx]
      exact mul_le_mul_of_nonneg_left ((U j).contact _ _) ((U i).μ.nonneg _ hx)
    _ = _ := by
      rw [←sum_mul]
      change (U i).μ.total * (4*w) = _
      rw [(U i).prob,one_mul]

lemma any_clash (hw : 0 ≤ w) :
    (draws U).chance (fun f => ∃ i j, clashing U i j f) ≤
      (Fintype.card ι:ℝ)^2 * (4*w) := by
  classical
  apply ((draws U).union_le (univ ×ˢ univ) (fun t f => clashing U t.1 t.2 f) ?_).trans
  · apply (sum_le_sum (fun t _ => clash_bound U hw t.1 t.2)).trans_eq
    rw [sum_const,nsmul_eq_mul,card_product,card_univ,Nat.cast_mul,sq]
  rintro f _ ⟨i,j,hij⟩
  exact ⟨(i,j),by simp,hij⟩

lemma any_failure (hw : 0 ≤ w) {T : Finset ℕ} (hT : ∀ N ∈ T, Target X N) (a : ℕ) :
    (draws U).chance (too_many U T a) ≤ (T.card:ℝ) * ((Fintype.card ι:ℝ)*w)^a := by
  classical
  apply ((draws U).union_le T (fun N f =>
    ∃ S : Finset ι, S.card = a ∧ ∀ i ∈ S, misses U N i (f i)) (fun f _ h => h)).trans
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro N hN
  exact (draws U).many_fail hw (misses U N) (fun i => (U i).fails N (hT _ hN)) a

include U
/-- A finite version with explicit error terms. -/
theorem preselect (hw : 0 ≤ w) {T : Finset ℕ} (hT : ∀ N ∈ T, Target X N) (a : ℕ)
    (ht : (Fintype.card ι:ℝ)^2*(4*w) + T.card * ((Fintype.card ι:ℝ)*w)^a < 1) :
    ∃ p : ι → ℕ, (∀ i, FirstPair X c (lengths i) (p i)) ∧
      (∀ i j, i ≠ j → Disjoint (ends (p i) (lengths i)) (ends (p j) (lengths j))) ∧
      ∀ N ∈ T, ∃ E : Finset ι, E.card < a ∧ ∀ i ∉ E, Complete X c M (lengths i) N (p i) := by
  classical
  have h := ((draws U).or_le _ _).trans (add_le_add (any_clash U hw) (any_failure U hw hT a))
  obtain ⟨f,hf,he⟩ := (draws U).avoid (h.trans_lt ht)
  refine ⟨starts U f,fun i => (U i).pair _ ((draws U).support hf i),?_,?_⟩
  · intro i j hij
    exact of_not_not fun h => he (Or.inl ⟨i,j,hij,h⟩)
  intro N hn
  let E := univ.filter (fun i => misses U N i (f i))
  refine ⟨E,?_,?_⟩
  · by_contra! h
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq h
    exact he (Or.inr ⟨N,hn,S,hs,fun i hi => (mem_filter.mp (hS hi)).2⟩)
  intro i hi
  exact of_not_not fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)

end
end Goldbach.Shared
