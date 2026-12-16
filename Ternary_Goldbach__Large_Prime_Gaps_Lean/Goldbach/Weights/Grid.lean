import Goldbach.Weights.Amplitude

/-!
# Independent divisor choices for each shift

The product over labels is a Cartesian product of powersets. Restriction
by rows and the CRT decomposition by columns operate on the same flags.
-/
namespace Goldbach.Weights
open Finset
noncomputable section

abbrev Family := Finset ℕ → ℝ

def pick (A : Flags) (i : ℕ) := (row A i).image Prod.snd
def line (i : ℕ) (s : Finset ℕ) : Flags := {i} ×ˢ s

def voltage (s : Finset ℕ) := ∏ p ∈ s, v p

def prodCoeff (I : Finset ℕ) (a : Family) (A : Flags) :=
  ∏ i ∈ I, a (pick A i)

def logCost (A : Flags) := ∑ u ∈ A, Real.log u.2
def cost (s : Finset ℕ) := ∑ p ∈ s, Real.log p

def mass (P : Finset ℕ) (a : Family) : ℝ :=
  ∑ s ∈ P.powerset, a s ^ 2 * voltage s

def gain (P : Finset ℕ) (a : Family) : ℝ := ∑ s ∈ P.powerset, a s * voltage s

def budget (P : Finset ℕ) (a : Family) (g : Finset ℕ → ℝ) :=
  ∑ s ∈ P.powerset, (a s ^ 2 * voltage s) * g s

variable {I P s t : Finset ℕ} {i j : ℕ} {A B : Flags}

lemma voltage_pos (hp : Primes s) : 0 < voltage s := prod_pos (fun _ h => v_pos (hp _ h))
lemma mass_nn (hp : Primes P) (a : Family) : 0 ≤ mass P a :=
  sum_nonneg fun _ h => mul_nonneg (sq_nonneg _) (voltage_pos (hp.sub (mem_powerset.mp h))).le
lemma mass_one (hp : Primes P) {a : Family} (h : a ∅ = 1) : 1 ≤ mass P a := by
  have h0 : ∅ ∈ P.powerset := mem_powerset.mpr (empty_subset _)
  apply le_trans _ (single_le_sum (f:=fun s => a s ^ 2 * voltage s)
    (fun _ hm => mul_nonneg (sq_nonneg _) (voltage_pos (hp.sub (mem_powerset.mp hm))).le) h0)
  simp [h,voltage]

@[simp] lemma mem_pick {p : ℕ} : p ∈ pick A i ↔ (i,p) ∈ A := by
  simp only [pick,mem_image,row,mem_slice]
  exact ⟨by rintro ⟨⟨a,b⟩,⟨ha,rfl⟩,rfl⟩; exact ha,fun h => ⟨(i,p),⟨h,rfl⟩,rfl⟩⟩

lemma pick_mono (h : A ⊆ B) (i : ℕ) : pick A i ⊆ pick B i := fun _ ha =>
  mem_pick.mpr (h (mem_pick.mp ha))

lemma pick_subset (h : A ⊆ I ×ˢ P) (i : ℕ) : pick A i ⊆ P :=
  fun _ hp => (mem_product.mp (h (mem_pick.mp hp))).2

@[simp] lemma mem_line {u : Flag} : u ∈ line i s ↔ u.1 = i ∧ u.2 ∈ s := by simp only [line,mem_product,mem_singleton]

lemma line_subset (i : ℕ) (h : s ⊆ t) : line i s ⊆ line i t :=
  fun _ hu => mem_line.mpr ⟨(mem_line.mp hu).1,h (mem_line.mp hu).2⟩

@[simp] lemma pick_line (i : ℕ) (s : Finset ℕ) : pick (line i s) i = s := by ext; simp
@[simp] lemma line_pick (A : Flags) (i : ℕ) : line i (pick A i) = row A i := by
  ext ⟨a,p⟩; simp [row]; grind

lemma split_grid (i : ℕ) (I P : Finset ℕ) :
    insert i I ×ˢ P = line i P ∪ I ×ˢ P := by
  ext; simp; tauto

lemma disjoint_grid (h : i ∉ I) (P : Finset ℕ) :
    Disjoint (line i P) (I ×ˢ P) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact h ((mem_line.mp hx).1 ▸ (mem_product.mp hy).1)

lemma line_image (i : ℕ) (s : Finset ℕ) : line i s = s.image (Prod.mk i) := by
  ext ⟨a,p⟩; simp [eq_comm,and_comm]

lemma line_cost (i : ℕ) (s : Finset ℕ) : logCost (line i s) = cost s := by
  rw [line_image,logCost,sum_image]
  · rfl
  exact fun _ _ _ _ h => (Prod.mk.inj h).2

lemma line_card (i : ℕ) (s : Finset ℕ) : (line i s).card = s.card := by simp [line]

lemma line_volt (i : ℕ) (s : Finset ℕ) :
    (∏ a ∈ line i s, variance a) = voltage s := by
  rw [line_image,prod_image]
  · rfl
  exact fun _ _ _ _ h => (Prod.mk.inj h).2

lemma sum_rows {R : Type*} [AddCommMonoid R] (I P : Finset ℕ) (i : ℕ) (hi : i ∉ I)
    (g : Flags → R) :
    ∑ A ∈ (insert i I ×ˢ P).powerset, g A =
      ∑ s ∈ P.powerset, ∑ B ∈ (I ×ˢ P).powerset, g (line i s ∪ B) := by
  rw [split_grid,split_subsets (disjoint_grid hi P)]
  symm
  apply sum_bij (fun s _ => line i s)
  · exact fun _ hs => mem_powerset.mpr (line_subset i (mem_powerset.mp hs))
  · exact fun s _ t _ h => by simpa using congrArg (fun X => pick X i) h
  · intro A ha
    have hh := mem_powerset.mp ha
    refine ⟨pick A i,mem_powerset.mpr (pick_subset hh _),?_⟩
    rw [line_pick]
    exact filter_true_of_mem (fun _ h => (mem_line.mp (hh h)).1)
  exact fun _ _ => rfl

lemma split_pick (h : A ⊆ I ×ˢ P) (hi : i ∉ I) (s : Finset ℕ) :
    pick (line i s ∪ A) i = s := by
  ext p
  have hn : (i,p) ∉ A := fun ha => hi (mem_product.mp (h ha)).1
  simp [hn]

lemma pick_other (s : Finset ℕ) (A : Flags) (hne : j ≠ i) :
    pick (line i s ∪ A) j = pick A j := by
  ext p; simp [hne]

lemma coeff_split (h : A ⊆ I ×ˢ P) (hi : i ∉ I) (s : Finset ℕ) (a : Family) :
    prodCoeff (insert i I) a (line i s ∪ A) = a s * prodCoeff I a A := by
  rw [prodCoeff,prod_insert hi,split_pick h hi]
  congr 1
  exact prod_congr rfl fun _ hj => by rw [pick_other _ _ (ne_of_mem_of_not_mem hj hi)]

lemma flags_disjoint (h : A ⊆ I ×ˢ P) (hi : i ∉ I) (s : Finset ℕ) :
    Disjoint (line i s) A := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hi ((mem_line.mp hx).1 ▸ (mem_product.mp (h hy)).1)

lemma cost_nonneg (A : Flags) : 0 ≤ logCost A :=
  sum_nonneg (fun _ _ => Real.log_natCast_nonneg _)

lemma subset_cost (A : Flags) (s : Finset ℕ) (i : ℕ) (hd : Disjoint (line i s) A) :
    logCost (line i s ∪ A) = cost s + logCost A := by
  rw [logCost,sum_union hd,←line_cost i s]; rfl

lemma voltage_split (h : A ⊆ I ×ˢ P) (hi : i ∉ I) (s : Finset ℕ) :
    ∏ u ∈ line i s ∪ A, variance u = voltage s * ∏ u ∈ A, variance u := by
  rw [prod_union (flags_disjoint h hi s),line_volt]

lemma energy_grid (I P : Finset ℕ) (a : Family) :
    energy (I ×ˢ P) variance (prodCoeff I a) = mass P a ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [energy,prodCoeff]
  | @insert i I hi ih =>
    rw [energy,sum_rows _ _ _ hi,card_insert_of_notMem hi,pow_succ',←ih]
    conv_rhs => lhs; unfold mass
    rw [sum_mul]
    apply sum_congr rfl
    intro s hs
    rw [energy,mul_sum]
    apply sum_congr rfl
    intro A ha
    have h := mem_powerset.mp ha
    rw [coeff_split h hi,voltage_split h hi]
    ring

end
end Goldbach.Weights
