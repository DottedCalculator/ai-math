import Goldbach.Strings.Assembly

/-! # Two progressions suitable for every subset of a fixed layout -/
namespace Goldbach.Strings
open Finset
noncomputable section

variable {X c : ℝ} {d A Q K J N : ℕ} {S : Finset ℕ}

theorem Layout.classes (F : Layout X c d A Q S) (hk : S.card = K)
    (hcov : Cover A Q J K) (hn : Target X N) (hx : 2 ≤ X) :
    ∃ a b, Sparse A Q a J ∧ Sparse A Q b J ∧ Allowed .first Q a S ∧
      Allowed .second Q b S ∧ Joint Q a b N ∧ a ≡ 1 [MOD d] ∧ Signs N d b := by
  have hsize (p : ℕ) : (leftEx S p).card ≤ cutoff K := by
    apply card_image_le.trans
    rw [hk]; unfold cutoff; omega
  have hleft : ∀ p : ℕ, p.Prime → p ∣ A → avoids (leftEx S) p 1 := by
    intro p hp hd w hw he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have hi' := F.common _ hp hd i hi
    have hz := (he.add_right i).trans (minusMod_spec hp.pos 0 i)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hi').mpr (Nat.modEq_zero_iff_dvd.mp hz))
  obtain ⟨a,ha,hs,h₁⟩ := hcov.chooseClass 1 (leftEx S) hsize hleft
  obtain ⟨z,hz⟩ := signed_class A N F.positive
  have hcomp := hz.compatible (hn.two_le hx) hn.1
  let ban := fun p => insert (minusMod p N a) S
  have hcost (p : ℕ) : (ban p).card ≤ cutoff K := by
    apply (card_insert_le ..).trans
    rw [hk]; unfold cutoff; omega
  have hright : ∀ p : ℕ, p.Prime → p ∣ A → avoids ban p z := by
    intro p hp hd w hw he
    rcases mem_insert.mp hw with rfl|h
    · have hh := (he.add_right a).trans (minusMod_spec hp.pos N a)
      rw [add_comm z] at hh
      exact hcomp.avoid p hp hd (hh.symm.trans ((ha.of_dvd hd).add_right z))
    have hno := hp.coprime_iff_not_dvd.mp (hcomp.unit.of_dvd_left hd)
    exact hno ((he.dvd_iff dvd_rfl).mpr (F.common _ hp hd _ h))
  obtain ⟨b,hb,hs',h₂⟩ := hcov.chooseClass z ban hcost hright
  refine ⟨a,b,hs,hs',allowed_left h₁,?_,?_,ha.of_dvd F.multiple_d,
    (hz.transfer hb).of_dvd F.multiple_d⟩
  · exact fun p hp hd i hi => h₂ p hp hd i (mem_insert_of_mem hi)
  intro p hp hd he
  apply h₂ p hp hd _ (mem_insert_self ..)
  rw [add_comm a] at he
  exact Nat.ModEq.add_right_cancel' a (he.symm.trans (minusMod_spec hp.pos N a).symm)

end
end Goldbach.Strings
