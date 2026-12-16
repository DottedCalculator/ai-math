import Goldbach.Weights.Profile
import Goldbach.Weights.Leakage

/-!
# Joining two polynomials on disjoint labels

Independence is used only in computing the reference diagonal, where the
mass of the product is exactly the product of the masses. The actual
complete mean may mix the two families at any shared prime.
-/

namespace Goldbach.Weights
open Finset
noncomputable section

def join (U V : Flags) (f g : Flags → ℝ) (A : Flags) := f (A ∩ U) * g (A ∩ V)

variable {U V A B : Flags} {f g E F : Flags → ℝ} {m n : ℝ}

lemma join_union (hd : Disjoint U V) (ha : A ⊆ U) (hb : B ⊆ V) (f g : Flags → ℝ) :
    join U V f g (A ∪ B) = f A * g B := by
  rw [join,union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr ha,
    inter_eq_left.mpr hb, disjoint_iff_inter_eq_empty.mp (hd.mono_left ha),
    disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hb),empty_union,union_empty]

lemma amplitude_join (hd : Disjoint U V) (r : Flag → ℕ) (f g : Flags → ℝ) (t : ℕ) :
    amplitude (U ∪ V) r (join U V f g) t = amplitude U r f t * amplitude V r g t := by
  rw [amplitude,amplitude,amplitude, split_subsets hd, sum_mul_sum]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro B hB
  have ha := mem_powerset.mp hA
  have hb := mem_powerset.mp hB
  rw [join_union hd ha hb, basis, prod_union (hd.mono ha hb)]
  unfold basis; ring

lemma square_join (hd : Disjoint U V) (r : Flag → ℕ) (f g : Flags → ℝ) (t : ℕ) :
    squareWeight (U ∪ V) r (join U V f g) t = squareWeight U r f t * squareWeight V r g t := by
  rw [squareWeight,amplitude_join hd,mul_pow]; rfl

lemma energy_join (hd : Disjoint U V) (f g : Flags → ℝ) :
    energy (U ∪ V) variance (join U V f g) = energy U variance f * energy V variance g := by
  rw [energy,energy,energy, split_subsets hd,sum_mul_sum]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro B hB
  have ha := mem_powerset.mp hA
  have hb := mem_powerset.mp hB
  rw [join_union hd ha hb,prod_union (hd.mono ha hb)]
  ring

lemma Dominates.join (hf : Dominates U E f) (hg : Dominates V F g) :
    Dominates (U ∪ V) (Weights.join U V E F) (Weights.join U V f g) := by
  intro A _
  rw [Weights.join,Weights.join,abs_mul]
  exact mul_le_mul (hf _ inter_subset_right) (hg _ inter_subset_right) (abs_nonneg _)
    ((abs_nonneg _).trans (hf _ inter_subset_right))

lemma joint_dec {T : Finset ℕ} (hf : Dominates U E f) (hg : Dominates V F g)
    (he : Decreasing U E) (hh : DecreasesIn V F T) :
    DecreasesIn (U ∪ V) (join U V E F) T := by
  intro p hp A ha B hb
  rw [join,join,union_inter_distrib_right,union_inter_distrib_right]
  have hm : A ∩ V ⊆ col V p := fun _ hx =>
    mem_slice.mpr ⟨(mem_inter.mp hx).2,(mem_slice.mp (ha (mem_inter.mp hx).1)).2⟩
  have hn : B ∩ V ⊆ dropCol V p := fun _ hx =>
    mem_rest.mpr ⟨(mem_inter.mp hx).2,(mem_rest.mp (hb (mem_inter.mp hx).1)).2⟩
  have hU := union_subset (s:=A ∩ U) (t:=B ∩ U) inter_subset_right inter_subset_right
  have hV := union_subset (s:=A ∩ V) (t:=B ∩ V) inter_subset_right inter_subset_right
  exact mul_le_mul (he _ _ subset_union_right hU) (hh p hp _ hm _ hn)
    ((abs_nonneg _).trans (hg _ hV)) ((abs_nonneg _).trans (hf _ inter_subset_right))

lemma independent_decreasing (P T : Finset ℕ) (h : ∀ p ∈ T, p ∉ P)
    (I : Finset ℕ) (F : Flags → ℝ) : DecreasesIn (I ×ˢ P) F T := by
  intro p hp A ha B _
  have he : A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a hm
    obtain ⟨hx,he⟩ := mem_slice.mp (ha hm)
    exact h p hp (he ▸ (mem_product.mp hx).2)
  rw [he,empty_union]

/-- A decreasing majorant with known diagonal mass. -/
structure Bounds (U : Flags) (f E : Flags → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  dom : Dominates U E f
  mono : Decreasing U E
  total : energy U variance E = m

lemma Bounds.join (a : Bounds U f E m) (b : Bounds V g F n) (hd : Disjoint U V) :
    Bounds (U ∪ V) (Weights.join U V f g) (Weights.join U V E F) (m*n) := by
  refine ⟨mul_pos a.pos b.pos,a.dom.join b.dom,?_,by rw [energy_join hd,a.total,b.total]⟩
  intro A B ha _
  unfold Weights.join
  exact mul_le_mul (a.mono _ _ (inter_subset_inter ha (Subset.refl _)) inter_subset_right)
    (b.mono _ _ (inter_subset_inter ha (Subset.refl _)) inter_subset_right)
    ((abs_nonneg _).trans (b.dom _ inter_subset_right))
    ((abs_nonneg _).trans (a.dom _ inter_subset_right))

variable {P I : Finset ℕ} {k : ℕ} {a : Family} {b R β : ℝ}

lemma Profile.bounds (H : Profile P k a b R) (I : Finset ℕ) :
    Bounds (I ×ˢ P) (coeff I a b R) (envelope I a) (mass P a ^ I.card) :=
  ⟨pow_pos H.norm_pos _, coeff_dom I P a b R, H.down I,energy_envelope ..⟩

lemma Positive.bounds_proj (H : Positive P k a R) (I : Finset ℕ) :
    Bounds (I ×ˢ P) (projected I P a 0 R) (fun A => envelope I a A * gain P a)
      (mass P a ^ I.card * gain P a ^ 2) :=
  ⟨mul_pos (pow_pos H.norm_pos _) (pow_pos H.gain_pos _),H.dom I,H.down_gain I,
    by rw [energy_mul,energy_envelope]⟩

lemma Cancels.bounds_proj (H : Cancels P k a b β R) (I : Finset ℕ) :
    Bounds (I ×ˢ P) (projected I P a b R) (envelope I a) (mass P a ^ I.card) :=
  ⟨pow_pos H.norm_pos _,H.dom I,H.down I,energy_envelope ..⟩

lemma grid_sep {J Y : Finset ℕ} (hd : Disjoint I J) (P : Finset ℕ) :
    Disjoint (I ×ˢ P) (J ×ˢ Y) :=
  disjoint_left.mpr fun _ h h' => disjoint_left.mp hd (mem_product.mp h).1 (mem_product.mp h').1

end
end Goldbach.Weights
