import Analytic.Weights.Minorant
import Goldbach.Shared.Forced
import Goldbach.Shared.Factors

/-! # Refined twisted means of the second and third rows -/
namespace Goldbach.Shared
open Finset Real Weights
noncomputable section

variable {D : Design} {s : ℚ} {I J : SetP} {w : Law} {r : Flag → ℕ}

def rateAt (D : Design) (s : ℚ) := factor (decay D.B D.k) s

lemma rateAt_pos (D : Design) (s : ℚ) : 0 < rateAt D s :=
  prod_pos fun _ h => decay_pos (Nat.prime_of_mem_primeFactors h) _ _

lemma rateAt_lower (hs : s.den ∣ period D.P) :
    1/(s.den:ℝ) ≤ rateAt D s := by
  have he : 1/(s.den:ℝ) = ∏ p ∈ pieces s, 1/(p:ℝ) := by
    rw [prod_div_distrib,prod_const_one,←Nat.cast_prod]
    exact congrArg (fun n : ℕ => 1/(n:ℝ)) (period_pieces D.env.primes hs).symm
  rw [he]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ hp => decay_lower (Nat.prime_of_mem_primeFactors hp) _ _)

theorem twists {U : Flags} {E f : Flags → ℝ} {m : ℝ}
    (hw : RegularRoots D.P U r w) (ht : Fits D.P D.B D.k D.x U)
    (hh : Bounds U f E m) (hd : s.den ∣ period D.P) :
    let val := ‖complete w (period D.P) (squareWeight U r f) s‖
    val ≤ 2*m*rateAt D s ∧
      ∀ F : Flags → ℝ, Dominates U F f → DecreasesIn U F (D.P \ D.B) →
        pieces s ⊆ D.P \ D.B →
        val ≤ rateAt D s * (2 * (energy U variance F + (1/D.x^20)*m)) := by
  dsimp only
  have hv : ∀ a ∈ U, 0 ≤ variance a := fun _ hi => (hw.variance_pos _ hi).le
  have hper : Periodic (squareWeight U r f) (period D.P) := fun _ _ => square_periodic hw.cols r f
  obtain ⟨χ,hχ⟩ := twist_exists hw.primes hd
  have hp' := pieces_sub hw.primes hd
  rw [complete_of_dvd hw.primes.pos hper hd]
  simp_rw [hχ.product]
  rw [moment hw.primes hw.cols]
  let fee := fun p : ℕ => if p ∈ s.den.primeFactors then decay D.B D.k p else err U p
  have hk : ∀ p ∈ D.P,
      columnNorm U (errorKernel (gram w r χ) variance s.den.primeFactors) p ≤ fee p := by
    intro p hp
    by_cases hb : p ∈ s.den.primeFactors
    · have htw := hw.twisted (χ:=χ) hp (fun n _ => (hχ.unit p hp n).le)
        (hχ.local_sum hw.primes w p hp (Nat.dvd_of_mem_primeFactors hb))
      simpa only [columnNorm,errorKernel,ite_eq_left hb,fee] using htw.trans (ready D.env ht hp)
    have hn : ¬p ∣ s.den := fun hdp => hb (Nat.mem_primeFactors.mpr
      ⟨hw.primes _ hp,hdp,s.den_nz⟩)
    simpa only [columnNorm,errorKernel,ite_eq_right hb,notMem_empty,↓reduceIte,
      fee,gram,hχ.trivial p hp hn,err] using hw.principal hp
  have hfac : ∏ p ∈ pieces s, fee p = rateAt D s :=
    prod_congr rfl fun _ hp => ite_eq_left hp
  have hbound : ∏ p ∈ D.P \ s.den.primeFactors, (1 + fee p) ≤ 2 := by
    have he : ∏ p ∈ D.P \ s.den.primeFactors, (1 + fee p) =
        ∏ p ∈ D.P \ s.den.primeFactors, (1 + err U p) := prod_congr rfl fun p hp =>
      by simp only [fee,ite_eq_right (mem_sdiff.mp hp).2]
    rw [he]
    apply (prod_bound (fun _ _ => err_nn ..)).trans
    apply le_trans (exp_le_exp.mpr (show (∑ p ∈ D.P \ s.den.primeFactors, err U p) ≤
        ∑ p ∈ D.P, err U p from sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun _ _ _ => err_nn ..)))
    linarith [D.env.exp_bound ht]
  have hrate := rateAt_pos D s
  have hm := hh.pos
  constructor
  · apply (form_bound hw.cols hv hh.dom hh.dom hh.mono hp' hk).trans
    rw [hfac,hh.total]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hrate.le) hm.le).trans_eq
      (by ring)
  intro F hdom hdec hsub
  apply (forced_envelope hw.cols hv hh.dom hh.mono hdom hdec D.env.sub hsub hk).trans
  rw [hfac,hh.total]
  have he : (∑ p ∈ D.B, fee p) = ∑ p ∈ D.B, err U p := by
    apply sum_congr rfl
    intro p hp
    exact ite_eq_right (fun h => (mem_sdiff.mp (hsub h)).2 hp)
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hrate.le
  apply mul_le_mul hbound _ _ (by norm_num)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (D.env.err_large ht) hm.le)
  exact add_nonneg (energy_nonneg hv F) (mul_nonneg (sum_nonneg fun _ _ => err_nn ..) hm.le)

theorem weight_twist (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) (hs : s.den ∣ period D.P) :
    ‖complete w (period D.P) (D.weight I J r) s‖ ≤ 2*D.normal I J * rateAt D s :=
  (twists hw (D.fits hi hj) (D.main_bounds hd) hs).1

def toll (D : Design) (s : ℚ) := D.x ^ (pieces s ∩ D.B).card

lemma toll_ge (D : Design) (s : ℚ) : 1 ≤ toll D s := one_le_pow₀ D.env.pos

lemma miss_twist (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) (hs : s.den ∣ period D.P) (hx : 1000 ≤ D.x) (i : ℕ) :
    ‖complete w (period D.P) (D.missed I J r i) s‖ ≤
      2 * D.normal I J * rateAt D s * (toll D s / D.x) := by
  let V := J.erase i
  have hv : V.card ≤ D.h := (card_le_card (erase_subset _ _)).trans hj
  have hv' : Disjoint I V := hd.mono_right (erase_subset ..)
  have hh := D.miss_bounds hv'
  have h := twists (hw.subset (Subset.refl I) (erase_subset i J)) (D.fits hi hv) hh hs
  have hrate := rateAt_pos D s
  have hm := D.normal_pos I V
  have hm' := D.normal_pos I J
  have hx0 : 0 < D.x := by linarith
  have ht := toll_ge D s
  by_cases he : (pieces s ∩ D.B) = ∅
  · obtain ⟨hdom,hdec⟩ := D.miss_better I V
    have hsub : pieces s ⊆ D.P \ D.B := fun p hp =>
      mem_sdiff.mpr ⟨pieces_sub D.env.primes hs hp,
        fun hb => notMem_empty p (he ▸ mem_inter.mpr ⟨hp,hb⟩)⟩
    apply (h.2 _ hdom hdec hsub).trans
    have hsmall := D.miss_small hv' hv
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl) (by norm_num : (0:ℝ) ≤ 2)) hrate.le)
    change rateAt D s * (2 * (D.normal I V * (1/D.x^20) + 1/D.x^20 * D.normal I V)) ≤ _
    have hpow : 2 * D.x ≤ D.x^20 := by
      have hh' := pow_le_pow_right₀ D.env.pos (show 2 ≤ 20 by decide)
      nlinarith
    have he' : D.normal I V ≤ D.normal I J := D.normal_erase .. 
    calc
      _ = 2 * D.normal I V * rateAt D s * (2/D.x^20) := by ring
      _ ≤ _ := by
        have hle : 2/D.x^20 ≤ toll D s/D.x := by
          rw [div_le_div_iff₀ (by positivity) hx0]
          exact hpow.trans (le_mul_of_one_le_left (by positivity) ht)
        gcongr
  have hlarge : D.x ≤ toll D s :=
    le_self_pow₀ D.env.pos (card_pos.mpr (nonempty_iff_ne_empty.mpr he)).ne'
  apply h.1.trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) ((one_le_div hx0).mpr hlarge))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (D.normal_erase I J i)
    (by norm_num : (0:ℝ) ≤ 2)) hrate.le

lemma raw_twist (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r w) (hs : s.den ∣ period D.P) (hx : 1000 ≤ D.x) :
    ‖complete w (period D.P) (D.raw I J r) s‖ ≤
      4 * D.normal I J * (factor (rightFactor D.B D.k) s * factor (leftFactor D.B D.k D.x) s) := by
  have hrate := rateAt_pos D s
  have hm := D.normal_pos I J
  have hx0 : 0 < D.x := by linarith
  have ht := toll_ge D s
  have hp : 0 < toll D s := by linarith
  rw [factor,factor,decode_factor (D.env.primes.sub (pieces_sub D.env.primes hs))]
  change _ ≤ 4 * D.normal I J * (toll D s * rateAt D s)
  unfold Design.raw
  rw [complete_sub,complete_sum]
  apply (norm_sub_le ..).trans
  apply le_trans (add_le_add (weight_twist hd hi hj hw hs)
    ((norm_sum_le ..).trans (sum_le_sum fun i _ => miss_twist hd hi hj hw hs hx i)))
  rw [sum_const,nsmul_eq_mul]
  have hcard := (Nat.cast_le.mpr hj).trans D.few
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by positivity))).trans
  rw [show D.x * (2*D.normal I J*rateAt D s*(toll D s / D.x)) =
      2*D.normal I J*rateAt D s*toll D s by field_simp]
  linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ 2*D.normal I J*rateAt D s) ht]

end
end Goldbach.Shared
