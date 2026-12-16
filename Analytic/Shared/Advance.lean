import Analytic.Shared.Simultaneous
import Goldbach.Shared.Lists

/-! # Choosing a bounded list of first pairs before the targets -/
namespace Goldbach.Shared
open Real Filter Finset
noncomputable section

def listLimit (X : ℝ) := X ^ (1/131072:ℝ)
def exceptions : ℕ := 65536

lemma listLimit_top : Tendsto listLimit atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/131072)

lemma listLimit_sq {X : ℝ} (hx : 0 < X) : listLimit X ^ 2 = threshold X := by
  rw [listLimit,threshold,←Real.rpow_mul_natCast hx.le]
  norm_num

lemma threshold_pow {X : ℝ} (hx : 0 < X) :
    threshold X ^ (exceptions + 1) = X * threshold X := by
  rw [pow_succ,threshold,←Real.rpow_mul_natCast hx.le,
    show (1/65536:ℝ) * (exceptions:ℝ) = 1 by norm_num [exceptions],Real.rpow_one]

lemma error_budget {X n t : ℝ} (hx : 0 < X) (hl : 8 ≤ threshold X)
    (hn : 0 ≤ n) (h : n ≤ listLimit X) (ht' : t ≤ 2*X) :
    n^2*(4*loss X) + t * (n*loss X)^(exceptions+1) < 1 := by
  have hu : 0 < threshold X := by linarith
  have hs : n^2 ≤ threshold X := (pow_le_pow_left₀ hn h 2).trans_eq (listLimit_sq hx)
  have hnt : n ≤ threshold X := by nlinarith
  have hw := loss_pos hx
  have h₁ : n^2 * (4*loss X) ≤ 4/threshold X := by
    apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 4*loss X)).trans_eq
    rw [loss]; field_simp
  have h₂ : n*loss X ≤ 1/threshold X := by
    apply (mul_le_mul_of_nonneg_right hnt hw.le).trans_eq
    rw [loss]; field_simp
  have h₃ : t * (n * loss X)^(exceptions+1) ≤ 2/threshold X := by
    apply (mul_le_mul ht' (pow_le_pow_left₀ (by positivity) h₂ (exceptions+1))
      (by positivity) (by positivity)).trans_eq
    rw [one_div_pow,threshold_pow hx]
    field_simp
  apply lt_of_le_of_lt (add_le_add h₁ h₃)
  rw [←add_div,div_lt_one hu]
  linarith

variable {X c M : ℝ} {G : Finset ℕ}

lemma target_set (hx : 2 ≤ X) : ∃ T : Finset ℕ,
    (T.card:ℝ) ≤ 2*X ∧ ∀ n, n ∈ T ↔ Target X n := by
  classical
  let T := (range (⌊5*X/4⌋₊+1)).filter (Target X)
  refine ⟨T,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    rw [card_range]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 5*X/4 by linarith)]
  intro n
  exact ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2.2)),h⟩⟩

/-- A list may repeat a given length. The exceptional indices can vary with N. -/
def Advance (X c M : ℝ) (G : Finset ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ι → ℕ), (Fintype.card ι:ℝ) ≤ listLimit X →
    (∀ i, g i ∈ G) → ∃ p : ι → ℕ,
      (∀ i, FirstPair X c (g i) (p i)) ∧
      (∀ i j, i ≠ j → Disjoint (ends (p i) (g i)) (ends (p j) (g j))) ∧
      ∀ N, Target X N → ∃ E : Finset ι, E.card ≤ exceptions ∧
        ∀ i ∉ E, Complete X c M (g i) N (p i)

def Bounded (X c M : ℝ) (G : Finset ℕ) : Prop :=
  ∀ g ∈ G, ∃ P : Finset ℕ, P.card ≤ exceptions+1 ∧
    (∀ p ∈ P, FirstPair X c g p) ∧
    ∀ N, Target X N → ∃ p ∈ P, Complete X c M g N p

lemma advance (hx : 2 ≤ X) (hl : 8 ≤ threshold X)
    (h : ∀ g ∈ G, Nonempty (Pool X c M (loss X) g)) : Advance X c M G := by
  classical
  intro ι inst g hsize hg
  obtain ⟨T,ht,hT⟩ := target_set hx
  let U := fun i => Classical.choice (h (g i) (hg i))
  have hx0 : 0 < X := by linarith
  obtain ⟨p,hp,hdisj,hm⟩ := preselect U (loss_pos hx0).le
    (fun n hn => (hT n).mp hn) (exceptions+1)
    (error_budget hx0 hl (by positivity) hsize ht)
  refine ⟨p,hp,hdisj,?_⟩
  intro N hn
  obtain ⟨E,hE,he⟩ := hm N ((hT _).mpr hn)
  exact ⟨E,Nat.le_of_lt_succ hE,he⟩

lemma Advance.bounded (h : Advance X c M G) (hb : ((exceptions+1:ℕ):ℝ) ≤ listLimit X) :
    Bounded X c M G := by
  intro g hg
  let ι := Fin (exceptions+1)
  obtain ⟨p,hp,_,hN⟩ := h ι (fun _ => g) (by simpa [ι] using hb) (fun _ => hg)
  refine ⟨univ.image p,card_image_le.trans (by simp [ι]),?_,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact hp i
  intro N hn
  obtain ⟨E,he,hw⟩ := hN N hn
  have hi : ∃ i, i ∉ E := by
    by_contra! h'
    have ht : (univ : Finset ι) ⊆ E := fun i _ => h' _
    have hu := (card_le_card ht).trans he
    rw [card_univ,Fintype.card_fin] at hu
    exact (Nat.lt_succ_self _).not_ge hu
  obtain ⟨i,hi⟩ := hi
  exact ⟨p i,mem_image_of_mem _ (mem_univ i),hw i hi⟩

/-- One pair for each length, with boundedly many exceptions per target. -/
def EachLength (X c M : ℝ) (G : Finset ℕ) : Prop :=
  ∃ p : G → ℕ, (∀ i : G, FirstPair X c i (p i)) ∧
    (∀ i j : G, i ≠ j → Disjoint (ends (p i) i) (ends (p j) j)) ∧
    ∀ N, Target X N → ∃ E : Finset G, E.card ≤ exceptions ∧
      ∀ i ∉ E, Complete X c M i N (p i)

lemma length_small : ∀ᶠ X : ℝ in atTop, H X ≤ listLimit X := by
  filter_upwards [H_upper,
    (isLittleO_log_rpow_rpow_atTop (4:ℕ) (show (0:ℝ)<1/131072 by norm_num)).bound zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with X h₁ h₂ hx
  rw [rpow_natCast,norm_eq_abs,abs_of_nonneg (by positivity),norm_eq_abs,
    abs_of_nonneg (by positivity),one_mul] at h₂
  exact h₁.trans h₂

lemma Advance.each {K : ℝ} {d : ℕ} (h : Advance X c M G) (hG : DivisibleLengths X c K d G)
    (hh : 0 < H X) (hc : 0 < c) (hl : H X ≤ listLimit X) :
    EachLength X c M G := by
  have hs : G ⊆ Icc 1 ⌊H X⌋₊ := by
    intro g hg
    have he := hG.scale g hg
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp ((mul_pos hc hh).trans_le he.1),Nat.le_floor he.2⟩
  have ht := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  apply h G (fun i => i.val) _ (fun i => i.property)
  rw [Fintype.card_coe]
  exact (Nat.cast_le.mpr ht).trans ((Nat.floor_le hh.le).trans hl)

/-- Both shared-pair claims hold for the *same* length family. -/
def SharedFamilies : Prop :=
  ∃ (c K : ℝ) (M : ℝ → ℝ), 0 < c ∧ 0 < K ∧ NearLinear M ∧
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ c*H X →
      ∃ G : Finset ℕ, DivisibleLengths X c K d G ∧
        (∀ g ∈ G, ∀ T : Finset ℕ, (T.card:ℝ) ≤ X ^ (1/65536:ℝ) →
          (∀ N ∈ T, Target X N) →
          Many (M X) (fun p => FirstPair X c g p ∧ ∀ N ∈ T, Complete X c (M X) g N p)) ∧
        Advance X c (M X) G ∧ Bounded X c (M X) G ∧ EachLength X c (M X) G

theorem advance_and_shared (h : Pools) : SharedFamilies := by
  obtain ⟨c,K,M,hc,hK,hM,hp⟩ := h
  refine ⟨c,K,M,hc,hK,hM,?_⟩
  filter_upwards [hp,threshold_top.eventually (eventually_ge_atTop 8),
    listLimit_top.eventually (eventually_ge_atTop ((exceptions+1:ℕ):ℝ)),
    eventually_ge_atTop (2:ℝ),length_small,tendsto_H.eventually (eventually_gt_atTop 0)]
    with X hs hx hL hX hsmall hh d hd hD
  obtain ⟨G,hG,hg⟩ := hs d hd hD
  have ha := advance hX hx hg
  refine ⟨G,hG,?_,ha,ha.bounded hL,ha.each hG hh hc hsmall⟩
  intro g hm T hT hgood
  obtain ⟨U⟩ := hg g hm
  apply U.common T hgood
  have hx0 : 0 < threshold X := by linarith
  change (T.card:ℝ) ≤ threshold X at hT
  rw [loss,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end
end Goldbach.Shared
