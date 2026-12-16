import Goldbach.Exclusions
import Goldbach.Marking
import Goldbach.Mixing

/-!
# Finite sieve inputs for a single frame

The interface separates three problems. The preliminary sieve must work
for arbitrary bounded lists of forbidden residues. The row estimates are
one-dimensional first moments and leakage bounds. The last input is a
spectral approximation to a minorant for an isolated third prime.

The input does not ask for a gap, an aligned pair, or a representation
of N. The selection, congruences, geometry and counting are proved here
and in the imported modules.
-/

namespace Goldbach
open Finset Filter Asymptotics
noncomputable section

/-- The small set of possible survivors in a window. -/
def Sparse (D Q a J : ℕ) : Prop :=
  ∀ x : ℕ, 2*D ≤ x → x ≡ a [MOD Q] →
    ((Icc (x-2*D) (x+2*D)).filter (fun n => Q.Coprime n)).card ≤ J

structure Cover (D Q J k : ℕ) : Prop where
  pos : 0 < Q
  multiple : D ∣ Q
  chooseClass : ∀ (z : ℕ) (ex : ℕ → Finset ℕ),
    (∀ p, (ex p).card ≤ cutoff k) →
    (∀ t : ℕ, t.Prime → t ∣ D → avoids ex t z) →
    ∃ a, a ≡ z [MOD D] ∧ Sparse D Q a J ∧
      ∀ t : ℕ, t.Prime → t ∣ Q → avoids ex t a

/-- The output of one use of the row weight. -/
structure Sample (σ : Side) (X u : ℝ) (D Q a : ℕ) (T : Finset ℕ) (μ : Mass) : Prop where
  band : μ.On (σ.band X)
  residue : μ.On fun x => x ≡ a [MOD Q]
  cap : μ.Cap u
  moments : Moments σ D T μ

/-- Test measures placed under a row majorant. -/
structure TestMass (μ ν : Mass) (k : ℕ) : Prop where
  subset : μ.carrier ⊆ ν.carrier
  prob : μ.total = 1
  dom : μ.Dominated ν ((k:ℝ)^3)

/-- A collection of row weights. Different k-sets in a fixed progression
may have different weights. N is absent from the single-row requirements. -/
structure Sieve (X c M : ℝ) (k D : ℕ) (S : Finset ℕ) where
  Q : ℕ
  J : ℕ
  cover : Cover D Q J k
  u : ℝ
  A : ℝ
  u_pos : 0 < u
  A_pos : 0 < A
  loss : M * ((u * (k:ℝ)^3) * A) ≤ 1/4
  usable : Side → ℕ → Mass → Prop
  single : ∀ (σ : Side) (a : ℕ) (T : Finset ℕ), T ⊆ S → T.card = k →
    Sparse D Q a J → Allowed σ Q a T → ∃ μ, Sample σ X u D Q a T μ ∧ usable σ a μ
  spectral : ∀ a b N, Target X N → Joint Q a b N →
    ∀ μ ν, usable .first a μ → usable .second b ν →
    ∀ f g, TestMass f μ k → TestMass g ν k → Nonempty (Mixer f g N (c * H₀ X) A)

namespace Sieve
variable {X c M τ δ : ℝ} {k d D : ℕ} {S : Finset ℕ}
  (A : Sieve X c M k D S)

/-- A marked edge has a measure on its actual successful starts. -/
structure Selected (σ : Side) (a : ℕ) (e : Edge) (μ : Mass) : Prop where
  band : μ.On (σ.band X)
  residue : μ.On fun x => x ≡ a [MOD A.Q]
  cap : μ.Cap (A.u * (k:ℝ)^3)
  hits : μ.On (marks σ (c * H X) e)
  minorized : ∃ ν, A.usable σ a ν ∧ TestMass μ ν k

lemma select (hk : 2 ≤ k) (F : Frame S d D) (hD : (D:ℝ) ≤ X/100) (hr : c * H X < d)
    {σ : Side} {a : ℕ} {T : Finset ℕ} (hT : T ⊆ S) (ht : T.card = k)
    (hs : Sparse D A.Q a A.J) (ha : Allowed σ A.Q a T) :
    ∃ e ∈ edges T, ∃ μ, A.Selected σ a e μ := by
  obtain ⟨ν,hν,hus⟩ := A.single σ a T hT ht hs ha
  obtain ⟨e,he,hm⟩ := hν.moments.mark F hT hr (fun i hi => (hν.band i hi).ge hD)
  rw [ht] at hm
  have hp : 0 < (k:ℝ)^3 := pow_pos (by exact_mod_cast (show 0 < k by omega)) _
  obtain ⟨hn,hd⟩ := Mass.reweight hp hm
  refine ⟨e,he,_,?_,?_,Mass.restrict_cap hp hm hν.cap,ν.restrict_on _,ν,hus,
    ?_,hn,hd⟩
  · exact fun i hi => hν.band i (Mass.mem_restrict.mp hi).1
  · exact fun i hi => hν.residue i (Mass.mem_restrict.mp hi).1
  exact fun i hi => (Mass.mem_restrict.mp hi).1

include A in
lemma rows (hk : 2 ≤ k) (F : Admissible X τ δ k d D S)
    (hD : (D:ℝ) ≤ X/100) (hr : c * H X < d) : Nonempty (Rows X c M k D S) := by
  obtain ⟨a,ha,hs,havoid⟩ := A.cover.chooseClass 1 (leftEx S) F.left_size F.toFrame.left_ok
  let left := fun e => ∃ μ, A.Selected .first a e μ
  let right := fun e N z => ∃ b, b ≡ z [MOD D] ∧ Joint A.Q a b N ∧
    ∃ ν, A.Selected .second b e ν
  refine ⟨⟨left,right,?_,?_,?_⟩⟩
  · intro T ht hc
    exact A.select hk F.toFrame hD hr ht hc hs ((allowed_left havoid).subset ht)
  · intro T ht hc f z hunit hcomp
    have hok := F.toFrame.right_ok ht ha hunit (fun e he => (hcomp e he).2)
    obtain ⟨b,hb,hb',hbex⟩ := A.cover.chooseClass z (rightEx T a f) (right_size hc a f) hok
    obtain ⟨hbT,hj⟩ := allowed_right hbex
    obtain ⟨e,he,w⟩ := A.select hk F.toFrame hD hr ht hc hb' hbT
    exact ⟨e,he,b,hb,hj _ he,w⟩
  · rintro e _ N z hN _ ⟨f,hf⟩ ⟨b,hb,hj,g,hg⟩
    obtain ⟨μ,hμ,htf⟩ := hf.minorized
    obtain ⟨ν,hν,htg⟩ := hg.minorized
    obtain ⟨m⟩ := A.spectral a b N hN hj μ ν hμ hν f g htf htg
    have hu : 0 < A.u * (k:ℝ)^3 := mul_pos A.u_pos (pow_pos (by exact_mod_cast
      (show 0 < k by omega)) _)
    apply (m.many htf.prob htg.prob hf.cap hg.cap hu A.A_pos A.loss).mono
    intro x hx
    refine ⟨⟨hf.band x hx.1,((hf.residue x hx.1).of_dvd A.cover.multiple).trans ha,
      hf.hits x hx.1⟩,hx.2.mono ?_⟩
    intro y hy
    exact ⟨⟨hg.band y hy.1,((hg.residue y hy.1).of_dvd A.cover.multiple).trans hb,
      hg.hits y hy.1⟩,hy.2⟩

end Sieve

/-- A uniform analytic target. The parameter L bounds the *logarithmic*
loss from pointwise weight bounds and the progression modulus. -/
def SieveEstimates : Prop :=
  ∃ (k : ℕ) (τ : ℝ), 2 ≤ k ∧ 0 < τ ∧ τ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ (c : ℝ) (L : ℝ → ℝ), 0 < c ∧ c < δ ∧ L =o[atTop] Real.log ∧
      ∀ᶠ X : ℝ in atTop, ∀ (d D : ℕ) (S : Finset ℕ), Admissible X τ δ k d D S →
        Nonempty (Sieve X c (X / Real.exp (L X)) k D S)

theorem SieveEstimates.rows (est : SieveEstimates) : RowEstimates := by
  obtain ⟨k,τ,hk,hτ,hτ',h⟩ := est
  refine ⟨k,τ,hk,hτ,hτ',?_⟩
  intro δ hδ
  obtain ⟨c,L,hc,hcδ,hL,he⟩ := h δ hδ
  refine ⟨c,_,hc,nearLinear_of_log_loss hL,?_⟩
  filter_upwards [he,tendsto_H.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (0:ℝ), H_sublinear.bound (show (0:ℝ)<1/100 by norm_num)]
    with X hs hh hx hsmall
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hh,abs_of_nonneg hx] at hsmall
  intro d D S hF
  have hu := hF.upper.trans (mul_le_of_le_one_left hh.le hτ')
  obtain ⟨A⟩ := hs d D S hF
  exact A.rows hk hF (by linarith) ((mul_lt_mul_of_pos_right hcδ hh).trans_le hF.lower)

theorem of_sieve_estimates (h : SieveEstimates) : Theorem1i ∧ Theorem1ii :=
  of_row_estimates h.rows

end
end Goldbach
