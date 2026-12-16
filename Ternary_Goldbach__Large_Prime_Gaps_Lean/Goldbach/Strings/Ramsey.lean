import Goldbach.Ramsey
import Mathlib.Data.Finset.Powerset

/-! # Finite Ramsey selection on sets of an arbitrary fixed size -/
namespace Goldbach.Strings
open Finset

/-- The first bound thins a set so each edge gets the colour of one of
its vertices. The second thinning uses the pigeonhole principle. -/
private def nest (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => R (nest R n) + 1

def ramsey (q : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | m+1, k => nest (ramsey q m) (q*k)

variable {β : Type*} [Fintype β] [Nonempty β]

private def Homogeneous (m : ℕ) (R : ℕ → ℕ) (β : Type*) : Prop :=
  ∀ (k : ℕ) (S : Finset ℕ), R k ≤ S.card → ∀ col : Finset ℕ → β,
    ∃ T ⊆ S, T.card = k ∧ ∃ c, ∀ U ⊆ T, U.card = m → col U = c

omit [Fintype β] in
private lemma thin {m : ℕ} {R : ℕ → ℕ} (H : Homogeneous m R β)
    (col : Finset ℕ → β) (n : ℕ) (S : Finset ℕ) (h : nest R n ≤ S.card) :
    ∃ T ⊆ S, T.card = n ∧ ∃ f : ℕ → β, ∀ U ⊆ T, U.card = m+1 →
      ∃ x ∈ U, col U = f x := by
  classical
  induction n generalizing S with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,fun _ => Classical.arbitrary β,?_⟩
    intro U hU hu
    have := card_le_card hU
    simp at this; simp [this] at hu
  | succ n ih =>
    rw [nest] at h
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨V,hV,hv,c,hc⟩ := H (nest R n) (S.erase x)
      (by rw [card_erase_of_mem hx]; omega) (fun W => col (insert x W))
    obtain ⟨T,ht,hn,f,hf⟩ := ih V hv.ge
    have hsub := ht.trans hV
    have hnot : x ∉ T := fun h => notMem_erase _ _ (hsub h)
    refine ⟨insert x T,insert_subset hx (hsub.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hnot,hn],fun y => if y=x then c else f y,?_⟩
    intro U hU hu
    by_cases hmem : x ∈ U
    · refine ⟨x,hmem,?_⟩
      have hsm : U.erase x ⊆ T := fun y hy =>
        (mem_insert.mp (hU (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
      have he := hc _ (hsm.trans ht) (by rw [card_erase_of_mem hmem,hu]; omega)
      simpa [insert_erase hmem] using he
    have hsm : U ⊆ T := fun y hy =>
      (mem_insert.mp (hU hy)).resolve_left (fun he => hmem (he ▸ hy))
    obtain ⟨y,hy,he⟩ := hf U hsm hu
    have hne : y ≠ x := fun h => hmem (h ▸ hy)
    exact ⟨y,hy,by simpa [hne] using he⟩

theorem monochrome (m k : ℕ) (S : Finset ℕ) (h : ramsey (Fintype.card β) m k ≤ S.card)
    (col : Finset ℕ → β) :
    ∃ T ⊆ S, T.card = k ∧ ∃ c, ∀ U ⊆ T, U.card = m → col U = c := by
  classical
  induction m generalizing k S col with
  | zero =>
    rw [ramsey] at h
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq h
    exact ⟨T,hT,ht,col ∅,fun U _ hu => congrArg _ (card_eq_zero.mp hu)⟩
  | succ m ih =>
    rw [ramsey] at h
    obtain ⟨T,hT,ht,f,hf⟩ := thin (m:=m) (R:=ramsey (Fintype.card β) m) ih col _ S h
    obtain ⟨c,_,hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f:=f) (fun _ _ => mem_univ _) univ_nonempty
      (by rw [card_univ,ht] : (univ : Finset β).card * k ≤ T.card)
    obtain ⟨V,hV,hv⟩ := exists_subset_card_eq hc
    have ht' := hV.trans (filter_subset _ T)
    refine ⟨V,ht'.trans hT,hv,c,?_⟩
    intro U hu hcard
    obtain ⟨x,hx,he⟩ := hf U (hu.trans ht') hcard
    exact he.trans (mem_filter.mp (hV (hu hx))).2

def size (m k : ℕ) := max k (ramsey 2 m k)

/-- Each k-set has a left mark and a right mark. The two markings have
a common m-set once the ambient set is large enough. -/
theorem common_mark {m k : ℕ} {S : Finset ℕ} (hS : size m k ≤ S.card)
    (L R : Finset ℕ → Prop)
    (hl : ∀ T ⊆ S, T.card = k → ∃ U ⊆ T, U.card = m ∧ L U)
    (hr : ∀ T ⊆ S, T.card = k → ∃ U ⊆ T, U.card = m ∧ R U) :
    ∃ U ⊆ S, U.card = m ∧ L U ∧ R U := by
  classical
  obtain ⟨T,hT,ht,c,hc⟩ := monochrome m k S
    (by simpa using (le_max_right k (ramsey 2 m k)).trans hS :
      ramsey (Fintype.card Bool) m k ≤ S.card) (fun U => decide (L U))
  obtain ⟨V,hV,hv,l⟩ := hl T hT ht
  obtain ⟨U,hU,hu,r⟩ := hr T hT ht
  have h := (hc U hU hu).trans (hc V hV hv).symm
  exact ⟨U,hU.trans hT,hu,by simpa [l] using h,r⟩

end Goldbach.Strings
