import Goldbach.Strings.Statement

/-! # Counting layouts subject to pairwise exclusions -/
namespace Goldbach.Strings
open Finset
noncomputable section

abbrev Ban := ℕ → Finset ℕ
def free (Y : Finset ℕ) (b : Ban) (S : Finset ℕ) := Y \ S.biUnion b

def valid (b : Ban) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∉ b i

open Classical in
def layouts (Y : Finset ℕ) (b : Ban) (m : ℕ) := (Y.powersetCard m).filter (valid b)

structure FewBans (Y : Finset ℕ) (b : Ban) (K : ℕ) : Prop where
  self : ∀ i ∈ Y, i ∈ b i
  symm : ∀ i ∈ Y, ∀ j ∈ Y, j ∈ b i → i ∈ b j
  bound : ∀ i ∈ Y, (b i).card * (2*K) ≤ Y.card

variable {Y S : Finset ℕ} {b : Ban} {K m x : ℕ}

lemma mem_layouts : S ∈ layouts Y b m ↔ S ⊆ Y ∧ S.card = m ∧ valid b S := by
  classical
  simp only [layouts,mem_filter,mem_powersetCard,and_assoc]

namespace FewBans
variable (h : FewBans Y b K)
include h

lemma many_free (hs : S ∈ layouts Y b m) (hm : m < K) :
    Y.card ≤ 2*(free Y b S).card := by
  obtain ⟨hs,he,_⟩ := mem_layouts.mp hs
  have hh : (S.biUnion b).card * (2*K) ≤ Y.card * K := by
    calc
      _ ≤ (∑ i ∈ S, (b i).card) * (2*K) := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _ ∈ S, Y.card := by
        rw [sum_mul]
        exact sum_le_sum fun i hi => h.bound _ (hs hi)
      _ = Y.card * m := by rw [sum_const,smul_eq_mul,he,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hm.le
  rw [←mul_assoc,mul_comm _ 2] at hh
  have he' := Nat.le_of_mul_le_mul_right hh (show 0 < K by omega)
  have hh' := card_le_card_sdiff_add_card (s:=Y) (t:=S.biUnion b)
  unfold free
  omega

lemma extend (hs : S ∈ layouts Y b m) (hx : x ∈ free Y b S) :
    x ∉ S ∧ insert x S ∈ layouts Y b (m+1) := by
  obtain ⟨hS,hcard,hv⟩ := mem_layouts.mp hs
  obtain ⟨hx,hfree⟩ := mem_sdiff.mp hx
  have ht : ∀ i ∈ S, x ∉ b i := fun i hi hm => hfree (mem_biUnion.mpr ⟨i,hi,hm⟩)
  have hn : x ∉ S := fun hh => ht x hh (h.self _ hx)
  refine ⟨hn,mem_layouts.mpr ⟨insert_subset hx hS,by rw [card_insert_of_notMem hn,hcard],?_⟩⟩
  intro i hi j hj hne
  rcases mem_insert.mp hi with rfl|h₁ <;> rcases mem_insert.mp hj with rfl|h₂
  · exact (hne rfl).elim
  · exact fun h' => ht j h₂ (h.symm _ hx _ (hS h₂) h')
  · exact ht i h₁
  exact hv _ h₁ _ h₂ hne

lemma step (hm : m < K) :
    (layouts Y b m).card * Y.card ≤ 2 * ((layouts Y b (m+1)).card * (m+1)) := by
  let X := (layouts Y b m).sigma (free Y b)
  let Z := (layouts Y b (m+1)).sigma (fun S => S)
  have hinj : X.card ≤ Z.card := by
    apply card_le_card_of_injOn (fun a => ⟨insert a.2 a.1,a.2⟩)
    · rintro ⟨S,x⟩ ha
      obtain ⟨hs,hx⟩ := mem_sigma.mp ha
      exact mem_sigma.mpr ⟨(h.extend hs hx).2,mem_insert_self ..⟩
    rintro ⟨S,x⟩ hs ⟨T,y⟩ ht he
    obtain ⟨hS,hx⟩ := mem_sigma.mp hs
    obtain ⟨hT,hy⟩ := mem_sigma.mp ht
    have hn := (h.extend hS hx).1
    have hn' := (h.extend hT hy).1
    have hi : insert x S = insert y T := congrArg Sigma.fst he
    have hxy : x = y := congrArg (fun a : Σ _ : Finset ℕ, ℕ => a.2) he
    subst y
    have he' := congrArg (fun V => V.erase x) hi
    change x ∉ S at hn
    change x ∉ T at hn'
    simp only [erase_insert hn,erase_insert hn'] at he'
    rw [he']
  calc
    _ = ∑ _ ∈ layouts Y b m, Y.card := by rw [sum_const,smul_eq_mul]
    _ ≤ 2*X.card := by
      rw [show X = _ from rfl,card_sigma,mul_sum]
      exact sum_le_sum fun _ hs => h.many_free hs hm
    _ ≤ 2*Z.card := Nat.mul_le_mul_left _ hinj
    _ = _ := by
      unfold Z
      rw [card_sigma]
      congr 1
      rw [←smul_eq_mul,←sum_const]
      exact sum_congr rfl fun _ hs => (mem_layouts.mp hs).2.1

lemma count_nat (hm : m ≤ K) :
    Y.card ^ m ≤ (2^m*m.factorial) * (layouts Y b m).card := by
  induction m with
  | zero =>
    have hx : ∅ ∈ layouts Y b 0 := mem_layouts.mpr ⟨empty_subset _,rfl,by simp [valid]⟩
    simpa using (card_pos.mpr (show (layouts Y b 0).Nonempty from ⟨_,hx⟩))
  | succ m ih =>
    calc
      _ = Y.card ^ m * Y.card := pow_succ ..
      _ ≤ (2^m*m.factorial) * (layouts Y b m).card * Y.card :=
        Nat.mul_le_mul_right _ (ih (by omega))
      _ ≤ (2^m*m.factorial) * (2 * ((layouts Y b (m+1)).card * (m+1))) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (h.step hm)
      _ = _ := by rw [Nat.factorial_succ,pow_succ]; ring

lemma count : (Y.card:ℝ)^K ≤ ((2:ℝ)^K * K.factorial) * (layouts Y b K).card := by
  exact_mod_cast h.count_nat (le_refl K)

end FewBans
end
end Goldbach.Strings
