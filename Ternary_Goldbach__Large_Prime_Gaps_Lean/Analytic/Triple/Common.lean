import Analytic.Triple.Average

/-! # Fixing one aligned choice of the three edges -/
namespace Goldbach.Triple
open Finset Real
noncomputable section
open Classical

def allSignals (F G H : Finset Label) := (F ∪ G ∪ H).image Prod.snd

structure Admits (k K t : ℕ) (C U : ℝ) : Prop where
  arith : Arithmetic C
  lower : 4 ≤ t
  pos : 0 < U
  transfer : ∀ v : ℕ, 0 < v → ∀ F : Finset Signal, F.card ≤ 3*nLabels K →
    (∀ f ∈ F, Restricted (32*v) t C f) →
    ∃ B : Finset ℕ, B ⊆ Icc 1 v ∧ 0 < B.card ∧
      ((32*v:ℕ):ℝ)/B.card ≤ U ∧ Transferred (32*v) (signalBound k K) F B

lemma admittance {k : ℕ} (hk : 0 < k) (K : ℕ) :
    ∃ t : ℕ, ∃ C U : ℝ, Admits k K t C U := by
  obtain ⟨C,hC⟩ := arithmetic_exists
  obtain ⟨t,ht,U,hU,hs⟩ := transfer hC (signalBound_pos hk K) (3*nLabels K)
  exact ⟨t,C,U,hC,ht,hU,hs⟩

variable {F G H : Finset Label} {k K t d v : ℕ} {C V U R : ℝ} {L P Q : Line}

variable {strong : Graph → Prop} {fits : Relation3}

namespace Rows
variable (A : Rows F G H k K t d v C V U R L P Q strong fits)
include A

lemma total_signals : (allSignals F G H).card ≤ 3*nLabels K := by
  apply card_image_le.trans
  have h := card_union_le F G
  have h' := card_union_le (F ∪ G) H
  have h₁ := A.left.size
  have h₂ := A.middle.size
  have h₃ := A.right.size
  omega

lemma all_restricted : ∀ f ∈ allSignals F G H, Restricted (32*v) t C f := by
  intro f hf
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
  rcases mem_union.mp hp with h|h
  · exact (mem_union.mp h).elim (A.left.fourier _) (A.middle.fourier _)
  exact A.right.fourier _ h

theorem common (ha : Admits k K t C U) :
    ∃ p ∈ aligned fits d F G H, signalBound k K ≤
      ((32*v:ℕ):ℝ) * count (32*v) (11*v) p.1.2 p.2.1.2 p.2.2.2 := by
  obtain ⟨B,hB,hb,hcost,htransfer⟩ :=
    ha.transfer v A.vpos _ A.total_signals A.all_restricted
  obtain ⟨p,hp,hl⟩ := A.positive hB hb hcost
  obtain ⟨h₁,h₂,h₃⟩ := (mem_aligned.mp hp).1
  have hf : p.1.2 ∈ allSignals F G H :=
    mem_image_of_mem _ (mem_union_left _ (mem_union_left _ h₁))
  have hg : p.2.1.2 ∈ allSignals F G H :=
    mem_image_of_mem _ (mem_union_left _ (mem_union_right _ h₂))
  have hh : p.2.2.2 ∈ allSignals F G H := mem_image_of_mem _ (mem_union_right _ h₃)
  have h := htransfer _ hf _ hg _ hh (11*v)
  refine ⟨p,hp,?_⟩
  unfold tally at hl
  linarith only [h,hl]

end Rows
end
end Goldbach.Triple
