import Goldbach.Assembly

/-!
# Weighted extraction, specialized to Theorem 1

Unlike Corollary 29, Theorem 1 does not require the same first *pair*
to work for a power-sized list of targets. Therefore a lower bound on
one bilinear average per target suffices. We keep the two lower bounds
on the numbers of choices separate.
-/
namespace Goldbach
open Finset
noncomputable section

/-- A finite nonnegative weight on possible starts. Zero weights are allowed. -/
structure Mass where
  carrier : Finset ℕ
  w : ℕ → ℝ
  nonneg : ∀ n ∈ carrier, 0 ≤ w n

namespace Mass

def total (μ : Mass) := ∑ n ∈ μ.carrier, μ.w n

def avg (μ : Mass) (f : ℕ → ℝ) := ∑ n ∈ μ.carrier, μ.w n * f n

def On (μ : Mass) (P : ℕ → Prop) : Prop := ∀ n ∈ μ.carrier, P n

def Cap (μ : Mass) (u : ℝ) : Prop := μ.On fun n => μ.w n ≤ u

lemma total_nonneg (μ : Mass) : 0 ≤ μ.total := sum_nonneg μ.nonneg

lemma avg_mono (μ : Mass) {f g : ℕ → ℝ} (h : ∀ i ∈ μ.carrier, f i ≤ g i) :
    μ.avg f ≤ μ.avg g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (μ.nonneg i hi)

@[simp] lemma avg_const (μ : Mass) (a : ℝ) : μ.avg (fun _ => a) = μ.total * a :=
  (sum_mul ..).symm

lemma avg_add (μ : Mass) (f g : ℕ → ℝ) :
    μ.avg (fun n => f n + g n) = μ.avg f + μ.avg g := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_sub (μ : Mass) (f g : ℕ → ℝ) :
    μ.avg (fun n => f n - g n) = μ.avg f - μ.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (μ : Mass) (f : ℕ → ℝ) (c : ℝ) :
    μ.avg (fun n => f n * c) = μ.avg f * c := by simp only [avg, sum_mul, mul_assoc]

lemma avg_sum {ι : Type*} (μ : Mass) (T : Finset ι) (f : ι → ℕ → ℝ) :
    μ.avg (fun n => ∑ i ∈ T, f i n) = ∑ i ∈ T, μ.avg (f i) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]

lemma avg_abs (μ : Mass) (f : ℕ → ℝ) : |μ.avg f| ≤ μ.avg (fun n => |f n|) := by
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i hi => by rw [abs_mul,abs_of_nonneg (μ.nonneg i hi)]

open Classical in
def restrict (μ : Mass) (P : ℕ → Prop) : Mass :=
  ⟨μ.carrier.filter P, μ.w, fun n hn => μ.nonneg n (mem_filter.mp hn).1⟩

lemma mem_restrict {μ : Mass} {P : ℕ → Prop} {n : ℕ} :
    n ∈ (μ.restrict P).carrier ↔ n ∈ μ.carrier ∧ P n := by
  classical
  simp [restrict]

lemma restrict_on (μ : Mass) (P : ℕ → Prop) : (μ.restrict P).On P :=
  fun _ hn => (mem_restrict.mp hn).2

lemma restrict_total (μ : Mass) (P : ℕ → Prop) [DecidablePred P] :
    (μ.restrict P).total = ∑ n ∈ μ.carrier, if P n then μ.w n else 0 := by
  classical
  unfold total restrict
  simp only [sum_filter]
  apply sum_congr rfl
  intro n hn
  split_ifs <;> rfl

def normalize (μ : Mass) : Mass :=
  ⟨μ.carrier,fun n => μ.w n / μ.total,fun _ hi => div_nonneg (μ.nonneg _ hi) μ.total_nonneg⟩

lemma normalize_total {μ : Mass} (h : 0 < μ.total) : μ.normalize.total = 1 := by
  change (∑ n ∈ μ.carrier, μ.w n / μ.total) = 1
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h.ne'

lemma cap_normalize {μ : Mass} {u b : ℝ} (h : μ.Cap u) (hb : b ≤ μ.total)
    (hp : 0 < b) : μ.normalize.Cap (u/b) := by
  intro i hi
  exact (div_le_div_of_nonneg_left (μ.nonneg _ hi) hp hb).trans (div_le_div_of_nonneg_right (h _ hi) hp.le)

/-- If an average is above t, the excess is carried by the points above t.
The test function need not be nonnegative. -/
theorem many_above {μ : Mass} {u A t B : ℝ} {f : ℕ → ℝ} (hm : μ.total = 1)
    (hu : μ.Cap u) (hu0 : 0 < u) (hA : 0 < A) (hf : μ.On fun n => f n ≤ A)
    (ht : 0 ≤ t) (h : t + B * (u*A) ≤ μ.avg f) :
    Many B (fun n => n ∈ μ.carrier ∧ t < f n) := by
  classical
  let S := μ.carrier.filter (fun n => t < f n)
  refine ⟨S,?_,fun _ hn => mem_filter.mp hn⟩
  have hup : μ.avg f ≤ t + (S.card : ℝ) * (u*A) := by
    calc
      _ ≤ ∑ n ∈ μ.carrier, (μ.w n * t + if t < f n then u*A else 0) := by
        apply sum_le_sum
        intro n hn
        have hnn := μ.nonneg n hn
        split
        · exact (mul_le_mul_of_nonneg_left (hf n hn) hnn).trans
            ((mul_le_mul_of_nonneg_right (hu n hn) hA.le).trans
            (le_add_of_nonneg_left (mul_nonneg hnn ht)))
        · next hle => simpa using mul_le_mul_of_nonneg_left (le_of_not_gt hle) hnn
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_filter, sum_const, nsmul_eq_mul]
        change μ.total * t + _ = _
        rw [hm,one_mul]
  exact le_of_mul_le_mul_right (le_of_add_le_add_left (h.trans hup)) (mul_pos hu0 hA)

/-- A signed kernel lower bound produces distinct choices in both rows. -/
theorem nested {μ ν : Mass} {A u B : ℝ} {K : ℕ → ℕ → ℝ}
    (hm : μ.total = 1) (hn : ν.total = 1) (hμ : μ.Cap u) (hν : ν.Cap u)
    (hu : 0 < u) (ha : 0 < A) (hb : B * (u*A) ≤ 1/4)
    (hK : ∀ x ∈ μ.carrier, ∀ y ∈ ν.carrier, K x y ≤ A)
    (h : 1/2 ≤ μ.avg (fun x => ν.avg (K x))) :
    Many B (fun x => x ∈ μ.carrier ∧
      Many B (fun y => y ∈ ν.carrier ∧ 0 < K x y)) := by
  have hx : μ.On (fun x => ν.avg (K x) ≤ A) := by
    intro x hxx
    exact (ν.avg_mono (g := fun _ => A) (hK x hxx)).trans (by rw [avg_const,hn,one_mul])
  refine (many_above hm hμ hu ha hx (by norm_num : (0:ℝ) ≤ 1/4) (by linarith)).mono ?_
  rintro x ⟨hx',hval⟩
  exact ⟨hx',many_above hn hν hu ha (hK x hx') le_rfl (by linarith)⟩

end Mass
end
end Goldbach
