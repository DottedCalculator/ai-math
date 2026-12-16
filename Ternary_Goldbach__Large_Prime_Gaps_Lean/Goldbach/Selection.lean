import Goldbach.Assembly

/-!
# Choosing one edge before all the targets

Isolates the §14 argument from the analytic work. The row predicates mark
individual edges admitting suitable positive-mass sets of starts in each
row separately. In particular a right-row marking for target N does not
have to include data for any other target.
-/

open Finset
namespace Goldbach

/-- Data needed from the two rows on a single finite frame. The mixing
condition is applied only after the Ramsey step has fixed an edge. -/
structure Rows (X c B : ℝ) (k D : ℕ) (S : Finset ℕ) where
  left : Edge → Prop
  right : Edge → ℕ → ℕ → Prop
  first : ∀ T ⊆ S, T.card = k → ∃ e ∈ edges T, left e
  second : ∀ T ⊆ S, T.card = k → ∀ (f : Edge → ℕ) (z : ℕ),
    D.Coprime z → (∀ e ∈ edges T, Target X (f e) ∧ Compatible D (f e) z) →
    ∃ e ∈ edges T, right e (f e) z
  mix : ∀ e ∈ edges S, ∀ N z, Target X N → Compatible D N z →
    left e → right e N z →
    Many B fun x => LeftHit X (c * H X) D e x ∧
      Many B fun y => RightHit X (c * H X) D z e y ∧ Third N x y (c * H₀ X)

def smallCutoff (k : ℕ) := k^2 + 2

def cliqueSize (k : ℕ) :=
  ramseySize (Fintype.card (Option (RequestColor (smallCutoff k)))) k

variable {X c B : ℝ} {k d D N : ℕ} {S : Finset ℕ}

lemma Target.two_le (ht : Target X N) (hX : 2 ≤ X) : 2 ≤ N := by
  exact_mod_cast (show (2:ℝ) ≤ (N:ℝ) from hX.trans ht.2.1)

namespace Rows

theorem before_target (A : Rows X c B k D S) (hX : 2 ≤ X)
    (hD : (D : ℝ) ≤ X/100) (F : Frame S d D) (hS : cliqueSize k ≤ S.card) :
    ∃ e ∈ edges S, ∀ N : ℕ, Target X N →
      Representations X c B N (width e) (fun _ => True) := by
  let works := fun e N => ∃ z, Compatible D N z ∧ A.right e N z
  have ans : ∀ T ⊆ S, T.card = k → ∀ f : Edge → ℕ, ∀ b : RequestColor (smallCutoff k),
      (∀ e ∈ edges T, Target X (f e) ∧ requestColor D (smallCutoff k) (f e) = b) →
        ∃ e ∈ edges T, works e (f e) := by
    intro T hT ht f b hf
    have hcard : (edges T).card + 1 < smallCutoff k := by
      have := edges_card_le T
      rw [ht] at this
      unfold smallCutoff
      omega
    obtain ⟨z,hz,hc⟩ := common_class (edges T) f F.Dpos hcard
      (fun e he => ⟨(hf e he).1.two_le hX,(hf e he).1.1⟩) b (fun e he => (hf e he).2)
    obtain ⟨e,he,hr⟩ := A.second T hT ht f z hz (fun i hi => ⟨(hf i hi).1,hc i hi⟩)
    exact ⟨e,he,z,hc e he,hr⟩
  obtain ⟨e,he,hl,hall⟩ := universal_edge (requestColor D (smallCutoff k))
    (Target X) A.left works hS A.first ans
  refine ⟨e,he,?_⟩
  intro N hN
  obtain ⟨z,hc,hr⟩ := hall N hN
  exact assemble_many (by linarith) hD F he hN hc (fun _ _ => trivial)
    (A.mix e he N z hN hc hl hr)

theorem after_target (A : Rows X c B k D S) (hX : 2 ≤ X)
    (hD : (D : ℝ) ≤ X/100) (F : Frame S d D) (hS : cliqueSize k ≤ S.card)
    (hN : Target X N) :
    ∃ e ∈ edges S, Representations X c B N (width e)
      (fun q => width e ∣ q ^ 2 - 1 ∧ Signs N (width e) q) := by
  obtain ⟨z,hz⟩ := signed_class D N F.Dpos
  have hc := hz.compatible (hN.two_le hX) hN.1
  let works := fun (e : Edge) (_ : ℕ) => A.right e N z
  have ans : ∀ T ⊆ S, T.card = k → ∀ f : Edge → ℕ, ∀ b : RequestColor (smallCutoff k),
      (∀ e ∈ edges T, f e = N ∧ requestColor D (smallCutoff k) (f e) = b) →
        ∃ e ∈ edges T, works e (f e) :=
    fun T hT ht _ _ _ => A.second T hT ht (fun _ => N) z hc.unit (fun _ _ => ⟨hN,hc⟩)
  obtain ⟨e,he,hl,hall⟩ := universal_edge (requestColor D (smallCutoff k))
    (fun n => n = N) A.left works hS A.first ans
  refine ⟨e,he,assemble_many (by linarith) hD F he hN hc ?_
    (A.mix e he N z hN hc hl (hall N rfl))⟩
  intro q hq
  have hsign := (hz.of_dvd (F.divides _ he)).transfer hq
  exact ⟨hsign.square,hsign⟩

end Rows
end Goldbach
