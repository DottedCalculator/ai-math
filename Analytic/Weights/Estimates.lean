import Analytic.Weights.Gram
import Analytic.Weights.Transfer
import Goldbach.Weights.Cap

/-!
# Quantitative outputs of the product construction

All constants are explicit and tolerate losses in passing to the sums
over actual intervals. In particular the first-prime gain is retained
after reserving the full auxiliary weight for the neighbouring shifts.
-/
namespace Goldbach.Weights
open Finset Real
noncomputable section
namespace Design
variable (D : Design) {I J : Finset ℕ} {w : Law} {r : Flag → ℕ}

def Works (I J : Finset ℕ) (r : Flag → ℕ) (w : Law) : Prop :=
  RegularRoots D.P (D.FlagsAt I J) r w

lemma Works.subset {D : Design} (h : D.Works I J r w) {I' J' : Finset ℕ}
    (hi : I' ⊆ I) (hj : J' ⊆ J) : D.Works I' J' r w := by
  have hsub := D.subset hi hj
  have hs (p : ℕ) : col (D.FlagsAt I' J') p ⊆ col (D.FlagsAt I J) p :=
    filter_subset_filter _ hsub
  refine ⟨h.primes,fun _ ha => h.cols _ (hsub ha), fun p hp i h' => h.roots p hp i (hs _ h'),
    fun p hp => (h.separate _ hp).mono (hs p),?_⟩
  exact fun p hp => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hs p)))
    (mul_nonneg (by norm_num) (v_pos (h.primes _ hp)).le)).trans (h.sparse _ hp)

lemma near_mean {U : Flags} {f E : Flags → ℝ} {m : ℝ}
    (hw : RegularRoots D.P U r w) (hs : Fits D.P D.B D.k D.x U)
    (hh : Bounds U f E m) (he : m/4 ≤ energy U variance f) :
    m/5 ≤ realMean w (period D.P) (squareWeight U r f) ∧
    realMean w (period D.P) (squareWeight U r f) ≤ 2*m := by
  have h := hw.approx hh.dom hh.mono
  rw [mean_cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hh.total] at h
  have hu : energy U variance f ≤ m := by
    rw [← hh.total]
    apply sum_le_sum
    intro A hA
    have ha := mem_powerset.mp hA
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ hv => (hw.variance_pos _ (ha hv)).le)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh.dom _ ha) 2
  have h' := mul_le_mul_of_nonneg_right (D.env.exp_bound hs) hh.pos.le
  constructor <;> linarith only [hh.pos,hu,he,(abs_le.mp h).1,(abs_le.mp h).2,h']

lemma weight_mean (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) :
    D.normal I J / 5 ≤ realMean w (period D.P) (D.weight I J r) ∧
    realMean w (period D.P) (D.weight I J r) ≤ 2 * D.normal I J :=
  D.near_mean hw (D.fits hi hj) (D.main_bounds hd) (D.main_lower hd hi hj)

lemma prime_mean (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    {i : ℕ} (h : i ∈ I) (hw : D.Works (I.erase i) J r w)
    (hm : ∀ n ∈ w.region (period D.P), Miss D.P r i n) :
    D.normal I J * (gain D.P D.a ^ 2 / mass D.P D.a) / 5 ≤
    realMean w (period D.P) (D.weight I J r) := by
  have he := card_le_card (erase_subset i I) |>.trans hi
  have hs := hd.mono_left (erase_subset i I)
  have h' := (D.near_mean hw (D.fits he hj) (D.prime_bounds hs)
    (D.prime_lower hs he hj)).1
  have heq : realMean w (period D.P) (D.weight I J r) =
      realMean w (period D.P) (D.detect I J r i) := by
    unfold realMean
    rw [sum_congr rfl (fun n hn => D.at_prime hd h (hm _ hn))]
  rw [heq, D.normal_factor h J]
  have hpos := D.good.norm_pos
  convert h' using 1
  field_simp
  rfl

lemma miss_mean (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) (i : ℕ) :
    |realMean w (period D.P) (D.missed I J r i)| ≤ 4 * (1/D.x^20) * D.normal I J := by
  let V := J.erase i
  have hv : V.card ≤ D.h := (card_le_card (erase_subset _ _)).trans hj
  have hv' : Disjoint I V := hd.mono_right (erase_subset ..)
  have hh := D.miss_bounds hv'
  obtain ⟨hdom,hdec⟩ := D.miss_better I V
  have h := (show RegularRoots _ _ _ _ from hw.subset (Subset.refl I) (erase_subset i J)).leak
    D.env.sub hh.dom hh.mono hdom hdec
  rw [mean_cast,Complex.norm_real,Real.norm_eq_abs,hh.total] at h
  apply h.trans
  have ht := D.fits hi hv
  have hm := D.normal_pos I V
  have hn : 0 ≤ energy (D.FlagsAt I V) variance (D.missEnvelope I V) :=
    energy_nonneg (fun _ h => (v_pos (D.env.primes _ (ht.cols _ h))).le) _
  have hx := D.env.pos
  calc
    _ ≤ 2 * (D.normal I V * (1/D.x^20) + (1/D.x^20) * D.normal I V) := by
      apply mul_le_mul (by linarith [D.env.exp_bound ht])
      · exact add_le_add (D.miss_small hv' hv)
          (mul_le_mul_of_nonneg_right (D.env.err_large ht) hm.le)
      · exact add_nonneg hn (mul_nonneg (sum_nonneg fun _ _ => err_nn ..) hm.le)
      · norm_num
    _ = 4 * (1/D.x^20) * D.normal I V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (D.normal_erase _ _ _) (by positivity)

lemma decay {U : Flags} {E f : Flags → ℝ} {m : ℝ}
    (hw : RegularRoots D.P U r w) (hs : Fits D.P D.B D.k D.x U)
    (hh : Bounds U f E m) (s : ℚ) (hc : Supported w D.P s) :
    ‖complete w (period D.P) (squareWeight U r f) s‖ ≤
      2 * m * (s.den:ℝ)^(-(4/5:ℝ)) := by
  have h := hw.fourier (D.env.fourier hs) hh.dom hh.mono s hc
  rw [hh.total] at h
  apply h.trans
  have hpos := hh.pos
  have h₁ : exp (∑ p ∈ D.P, err U p) ≤ 2 := by linarith [D.env.exp_bound hs]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ (s.den:ℝ)^(-(4/5:ℝ)))) hpos.le).trans_eq (by ring)

lemma weight_decay (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) (s : ℚ) (hc : Supported w D.P s) :
    ‖complete w (period D.P) (D.weight I J r) s‖ ≤
      2 * D.normal I J * (s.den:ℝ)^(-(4/5:ℝ)) :=
  D.decay hw (D.fits hi hj) (D.main_bounds hd) s hc

lemma miss_decay (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) (i : ℕ) (s : ℚ) (hc : Supported w D.P s) :
    ‖complete w (period D.P) (D.missed I J r i) s‖ ≤
      2 * D.normal I J * (s.den:ℝ)^(-(4/5:ℝ)) := by
  have hs := D.fits hi ((card_le_card (erase_subset i J)).trans hj)
  exact (D.decay (hw.subset (Subset.refl I) (erase_subset i J)) hs
    (D.miss_bounds (hd.mono_right (erase_subset ..))) s hc).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (D.normal_erase I J i)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity))

def modLimit := exp (4 * D.R)
def sumLimit := exp (12 * D.R + 2)

lemma expansion {U : Flags} {f : Flags → ℝ} (hs : Fits D.P D.B D.k D.x U)
    (hf : short U f (D.R + D.R)) (r : Flag → ℕ) :
    Expansion (period D.P) D.modLimit D.sumLimit (squareWeight U r f) := by
  have h := square_expansion D.env.primes hs.cols hf r
  rw [show 2*(D.R+D.R) = 4*D.R by ring] at h
  exact h.weaken (exp_le_exp.mpr (by linarith [D.env.cost_sum hs] :
    6 * (D.R+D.R) + 2 * costSum U ≤ 12 * D.R + 2))

lemma weight_expansion (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) (r : Flag → ℕ) :
    Expansion (period D.P) D.modLimit D.sumLimit (D.weight I J r) :=
  D.expansion (D.fits hi hj) (D.main_short I J) r

lemma missed_expansion (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) (r : Flag → ℕ) (i : ℕ) :
    Expansion (period D.P) D.modLimit D.sumLimit (D.missed I J r i) :=
  D.expansion (D.fits hi ((card_le_card (erase_subset _ _)).trans hj)) (D.miss_short I _) r

end Design
end
end Goldbach.Weights
