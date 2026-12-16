import Goldbach.Power.Modulus
import Goldbach.Strings.Bans

/-! # Counting smooth parameters and then counting distinct gap lengths -/
namespace Goldbach.Power.Schedule
open Finset Triple Weights
noncomputable section
open Classical
variable {k b m t u : ℕ} (C : Schedule k b)

lemma fpos : 0 < C.F.card := card_pos.mpr ⟨_,C.id_mem⟩

lemma even (ht : C.T ≤ t) {e : Route} (he : e ∈ C.E t) : Even e.g := by
  have h := C.system t ht
  have hs := card_pos.mpr (show (C.S t).Nonempty from ⟨_,h.zero⟩)
  have hg := h.small 2 Nat.prime_two (by omega)
  obtain ⟨_,hu,hug,_⟩ := h.positions e he
  exact even_iff_two_dvd.mpr (hg.trans ((Nat.dvd_add_iff_right (h.common _ hu)).mpr
    (h.common _ hug)))

lemma smooth_parameters (ht : C.T ≤ m) (h : 0 < m) (hm : 8*C.F.card ≤ m)
    (hp : (∑ r ∈ primeSlice u (C.L*(2*m)), 1/(r:ℝ)) ≤ 1/(8*(↑(C.L*C.F.card:ℕ):ℝ))) :
    ∃ T ⊆ Icc m (2*m), m ≤ 2*T.card ∧ ∀ t ∈ T, C.Smooth u t := by
  let W := C.L*(2*m)
  let Z := Strings.forbidden u W (C.L*C.F.card)
  have hlarge : 16*(C.L*C.F.card) ≤ W := by
    unfold W
    have := Nat.mul_le_mul_left C.L hm
    linarith
  have hz : Z.card * (4*(C.L*C.F.card)) ≤ W :=
    Strings.forbidden_size (Nat.mul_pos C.pos C.fpos) hlarge hp
  have hz' : 2*(C.F.card*Z.card) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*C.L from Nat.mul_pos (by decide) C.pos)
    unfold W at hz
    linarith
  let bad (f : ℕ → ℕ) := (Icc m (2*m)).filter fun s => f s ∈ Z
  have hb (f : ℕ → ℕ) (hf : f ∈ C.F) : (bad f).card ≤ Z.card := by
    apply card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
    exact fun _ hi _ hj => C.mono f hf
      (ht.trans (mem_Icc.mp (mem_filter.mp hi).1).1)
      (ht.trans (mem_Icc.mp (mem_filter.mp hj).1).1)
  have he : (C.F.biUnion bad).card ≤ C.F.card*Z.card :=
    card_biUnion_le.trans ((sum_le_sum hb).trans_eq (by rw [sum_const,smul_eq_mul]))
  refine ⟨Icc m (2*m) \ C.F.biUnion bad,sdiff_subset,?_,?_⟩
  · have hle := card_le_card_sdiff_add_card (s:=Icc m (2*m)) (t:=C.F.biUnion bad)
    rw [Nat.card_Icc] at hle
    omega
  intro t ht' f hf p hpr hd
  obtain ⟨hin,hout⟩ := mem_sdiff.mp ht'
  obtain ⟨hl,hu⟩ := mem_Icc.mp hin
  obtain ⟨h₁,h₂⟩ := C.range f hf t (ht.trans hl)
  have hy : f t ≤ W := h₂.trans (Nat.mul_le_mul_left _ hu)
  have hp' := (Nat.le_of_dvd (h.trans_le (hl.trans h₁)) hd).trans hy
  by_contra! hno
  apply hout
  refine mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hin,mem_union_right _ ?_⟩⟩
  exact mem_biUnion.mpr ⟨p,mem_primeSlice.mpr ⟨hpr,hno,hp'⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨h.trans_le (hl.trans h₁),hy⟩,hd⟩⟩

lemma length_count (ht : C.T ≤ m) (P : ℕ → Prop) {T : Finset ℕ} (hT : T ⊆ Icc m (2*m))
    (h : ∀ t ∈ T, ∃ e ∈ C.E t, P e.g) :
    ∃ G : Finset ℕ, T.card ≤ C.F.card*G.card ∧
      ∀ g ∈ G, Even g ∧ m ≤ g ∧ g ≤ C.L*(2*m) ∧ P g := by
  let G := (Icc m (C.L*(2*m))).filter fun g => Even g ∧ P g
  let good (f : ℕ → ℕ) := T.filter fun t => f t ∈ G
  have hb (f : ℕ → ℕ) (hf : f ∈ C.F) : (good f).card ≤ G.card := by
    apply card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
    exact fun _ hi _ hj => C.mono f hf
      (ht.trans (mem_Icc.mp (hT (mem_filter.mp hi).1)).1)
      (ht.trans (mem_Icc.mp (hT (mem_filter.mp hj).1)).1)
  have sub : T ⊆ C.F.biUnion good := by
    intro t ht'
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hT ht')
    have h₀ := ht.trans hl
    obtain ⟨e,he,hp⟩ := h t ht'
    obtain ⟨f,hf,heq⟩ := C.gap_function h₀ he
    refine mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨ht',?_⟩⟩
    rw [←heq]
    obtain ⟨h₁,h₂⟩ := C.gap_size h₀ he
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.trans h₁,h₂.trans (Nat.mul_le_mul_left _ hu)⟩,
      C.even h₀ he,hp⟩
  refine ⟨G,(card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum hb).trans_eq (by rw [sum_const,smul_eq_mul]))),?_⟩
  intro g hg
  obtain ⟨hm,he,hp⟩ := mem_filter.mp hg
  exact ⟨he,(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hp⟩

end
end Goldbach.Power.Schedule
