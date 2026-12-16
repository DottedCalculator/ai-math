import Goldbach.Schur

/-!
# Main term and two spectral errors

The two rows have probability mass one. The kernel is real and may be
negative. The two frequency sums model the nonzero major arcs and the
Fourier expansion of the residual after subtracting all those arcs.
-/

namespace Goldbach
open Finset
noncomputable section

/-- An expansion into separable functions. Scales (for example the
factor √b on each side) are included in the individual functions. -/
structure Packet where
  ι : Type
  I : Finset ι
  left : ι → ℕ → ℂ
  right : ι → ℕ → ℂ
  a : ι → ℂ

namespace Packet

def value (P : Packet) (x y : ℕ) : ℝ :=
  (∑ i ∈ P.I, P.a i * P.left i x * P.right i y).re

def correlation (P : Packet) (μ ν : Mass) : ℂ :=
  ∑ i ∈ P.I, P.a i * μ.amp (P.left i) * ν.amp (P.right i)

lemma value_avg (P : Packet) (μ ν : Mass) :
    μ.avg (fun x => ν.avg (P.value x)) = (P.correlation μ ν).re := by
  have aux : ∀ x, ν.avg (P.value x) =
      (∑ i ∈ P.I, P.a i * P.left i x * ν.amp (P.right i)).re := by
    intro x
    unfold value
    rw [← Mass.amp_re, Mass.amp_sum]
    simp_rw [Mass.amp_mul_left]
  simp_rw [aux]
  rw [← Mass.amp_re, Mass.amp_sum]
  simp_rw [Mass.amp_mul,Mass.amp_mul_left]
  rfl

/-- The budget is expressed using only two separate row energies. -/
structure Budget (P : Packet) (μ ν : Mass) (ε : ℝ) : Prop where
  ok : ∃ A : ℝ, 0 ≤ A ∧ (∀ i ∈ P.I, ‖P.a i‖ ≤ A) ∧
    A * (μ.energy P.I P.left + ν.energy P.I P.right) ≤ 2 * ε

lemma Budget.bound {P : Packet} {μ ν : Mass} {ε : ℝ} (h : P.Budget μ ν ε) :
    |μ.avg (fun x => ν.avg (P.value x))| ≤ ε := by
  obtain ⟨A,hA,ha,hcost⟩ := h.ok
  rw [value_avg]
  apply (Complex.abs_re_le_norm _).trans
  refine (norm_sum_le ..).trans ?_
  have hle : 2 * ∑ i ∈ P.I, ‖P.a i * μ.amp (P.left i) * ν.amp (P.right i)‖ ≤
      A * (μ.energy P.I P.left + ν.energy P.I P.right) := by
    unfold Mass.energy
    rw [← sum_add_distrib, mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [norm_mul,norm_mul]
    let u := ‖μ.amp (P.left i)‖
    let v := ‖ν.amp (P.right i)‖
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    calc
      _ ≤ 2 * (A * u * v) := by gcongr; exact ha _ hi
      _ ≤ A * (u^2 + v^2) := by nlinarith only [mul_nonneg hA (sq_nonneg (u-v))]
  linarith only [hle,hcost]

theorem budget_of_bounds (P : Packet) {μ ν : Mass} {ε A L R : ℝ}
    (hA : 0 ≤ A) (ha : ∀ i ∈ P.I, ‖P.a i‖ ≤ A)
    (hl : μ.energy P.I P.left ≤ L) (hr : ν.energy P.I P.right ≤ R)
    (h : A * (L + R) ≤ 2 * ε) : P.Budget μ ν ε :=
  ⟨A,hA,ha,(mul_le_mul_of_nonneg_left (add_le_add hl hr) hA).trans h⟩

end Packet

/-- A third-prime minorant on a product of progressions. It is sufficient
to have a pointwise *lower* approximation by the spectral expansion. -/
structure Mixer (μ ν : Mass) (N : ℕ) (R A : ℝ) where
  kernel : ℕ → ℕ → ℝ
  major : Packet
  minor : Packet
  upper : ∀ x ∈ μ.carrier, ∀ y ∈ ν.carrier, kernel x y ≤ A
  supports : ∀ x ∈ μ.carrier, ∀ y ∈ ν.carrier, 0 < kernel x y → Third N x y R
  expansion : ∀ x ∈ μ.carrier, ∀ y ∈ ν.carrier,
    3/4 + major.value x y + minor.value x y ≤ kernel x y
  major_budget : major.Budget μ ν (1/8)
  minor_budget : minor.Budget μ ν (1/8)

namespace Mixer
variable {μ ν : Mass} {N : ℕ} {R A B u : ℝ}

theorem lower (m : Mixer μ ν N R A) (hm : μ.total = 1) (hn : ν.total = 1) :
    1/2 ≤ μ.avg (fun x => ν.avg (m.kernel x)) := by
  have h := μ.avg_mono (f := fun x => ν.avg (fun y => 3/4 + m.major.value x y +
      m.minor.value x y)) (g := fun x => ν.avg (m.kernel x))
      (fun x hx => ν.avg_mono (m.expansion x hx))
  simp only [Mass.avg_add,Mass.avg_const,hm,hn,one_mul] at h
  linarith only [h,(abs_le.mp m.major_budget.bound).1,(abs_le.mp m.minor_budget.bound).1]

theorem many (m : Mixer μ ν N R A) (hm : μ.total = 1) (hn : ν.total = 1)
    (hμ : μ.Cap u) (hν : ν.Cap u)
    (hu : 0 < u) (ha : 0 < A) (hb : B * (u*A) ≤ 1/4) :
    Many B (fun x => x ∈ μ.carrier ∧
      Many B (fun y => y ∈ ν.carrier ∧ Third N x y R)) := by
  apply (Mass.nested hm hn hμ hν hu ha hb m.upper (m.lower hm hn)).mono
  intro x hx
  exact ⟨hx.1,hx.2.mono fun y hy => ⟨hy.1,m.supports x hx.1 y hy.1 hy.2⟩⟩

end Mixer
end
end Goldbach
