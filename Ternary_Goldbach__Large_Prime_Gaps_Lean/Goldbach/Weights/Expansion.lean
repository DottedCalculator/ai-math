import Goldbach.Weights.Join

/-! # Exact expansions in single residue classes

A single bounded periodic function costs at most its period. Sums are
assembled by a dependent disjoint union, retaining their periods and
the sum of the coefficient costs.
-/
namespace Goldbach.Weights
open Finset
noncomputable section

/-- Use `Real` for both budgets to avoid rounding. -/
def Expansion (M : ℕ) (R B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ W : SievePoly, W.eval = f ∧ W.cost ≤ B ∧
    ∀ i ∈ W.I, (W.cell i).m ∣ M ∧ ((W.cell i).m:ℝ) ≤ R

namespace Expansion
variable {M m : ℕ} {f g : ℕ → ℝ} {B D R c : ℝ}

def atom (m : ℕ) (hm : 0 < m) (f : ℕ → ℝ) : SievePoly where
  ι := ℕ
  I := range m
  a := f
  cell i := ⟨m,i,hm⟩

lemma eval_atom (hm : 0 < m) (hf : ∀ i j, i ≡ j [MOD m] → f i = f j) :
    (atom m hm f).eval = f := by
  funext n
  have h₀ : n%m ∈ range m := mem_range.mpr (Nat.mod_lt _ hm)
  change (∑ i ∈ range m, f i * Cell.indicator ⟨m,i,hm⟩ n) = f n
  rw [sum_eq_single_of_mem _ h₀]
  · have hi : Cell.hits ⟨m,n%m,hm⟩ n := (Nat.mod_modEq n m).symm
    rw [Cell.indicator,ite_eq_left hi,mul_one,hf _ _ (Nat.mod_modEq n m)]
  intro i hi he
  have hn : ¬ Cell.hits ⟨m,i,hm⟩ n := fun h =>
    he ((Eq.trans h (Nat.mod_eq_of_lt (mem_range.mp hi))).symm)
  rw [Cell.indicator,ite_eq_right hn,mul_zero]

theorem periodic (hm : 0 < m) (hd : m ∣ M) (hl : (m:ℝ) ≤ R)
    (hf : ∀ i j, i ≡ j [MOD m] → f i = f j) (hb : ∀ n, |f n| ≤ c) :
    Expansion M R (m*c) f := by
  refine ⟨atom m hm f,eval_atom hm hf,?_,fun _ _ => ⟨hd,hl⟩⟩
  simpa only [atom,SievePoly.cost,sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s:=range m) (f:=fun n => |f n|) (g:=fun _ => c) (fun n _ => hb n))

lemma weaken (hf : Expansion M R B f) (hb : B ≤ D) : Expansion M R D f := by
  obtain ⟨W,h,hc,hm⟩ := hf
  exact ⟨W,h,hc.trans hb,hm⟩

lemma scale (hf : Expansion M R B f) (c : ℝ) : Expansion M R (|c| * B) (fun i => c*f i) := by
  obtain ⟨W,rfl,hc,hm⟩ := hf
  refine ⟨{W with a := fun i => c*W.a i},?_,?_,hm⟩
  · funext n
    simp only [SievePoly.eval,mul_sum,mul_assoc]
  simp only [SievePoly.cost,abs_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

lemma sub (hf : Expansion M R B f) (hg : Expansion M R D g) :
    Expansion M R (B+D) (fun n => f n - g n) := by
  obtain ⟨W,rfl,hw,hm⟩ := hf
  obtain ⟨V,rfl,hv,hn⟩ := hg
  let Z : SievePoly := ⟨W.ι ⊕ V.ι, W.I.disjSum V.I,Sum.elim W.a (fun i => -V.a i),
    Sum.elim W.cell V.cell⟩
  refine ⟨Z,?_,?_,?_⟩
  · funext n
    simp [Z,SievePoly.eval,sum_disjSum,sub_eq_add_neg]
  · simpa [Z,SievePoly.cost,sum_disjSum] using add_le_add hw hv
  rintro (i|i) hi
  · exact hm i (by simpa [Z] using hi)
  exact hn i (by simpa [Z] using hi)

theorem sum {ι : Type} (I : Finset ι) (F : ι → ℕ → ℝ) (b : ι → ℝ)
    (h : ∀ i ∈ I, Expansion M R (b i) (F i)) :
    Expansion M R (∑ i ∈ I, b i) (fun n => ∑ i ∈ I, F i n) := by
  classical
  let : Nonempty SievePoly := ⟨atom 1 (by decide) (fun _ => 0)⟩
  unfold Expansion at h
  choose! W hW using h
  let Z : SievePoly := ⟨Σ i, (W i).ι, I.sigma (fun i => (W i).I),
    fun p => (W p.1).a p.2, fun p => (W p.1).cell p.2⟩
  refine ⟨Z,?_,?_,?_⟩
  · funext n
    simp only [Z,SievePoly.eval, sum_sigma]
    exact sum_congr rfl fun i hi => congrFun (hW i hi).1 n
  · simp only [Z,SievePoly.cost,sum_sigma]
    exact sum_le_sum (fun i hi => (hW i hi).2.1)
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_sigma.mp hij
  exact (hW _ hi).2.2 j hj

end Expansion
end
end Goldbach.Weights
