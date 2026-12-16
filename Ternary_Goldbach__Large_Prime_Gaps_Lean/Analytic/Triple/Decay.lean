import Analytic.Weights.Supply

/-! # Complete coefficients for the three-pair estimate -/
namespace Goldbach.Weights
open Finset _root_.Goldbach.Fourier
noncomputable section

variable {P : Finset ℕ} {U : Flags} {r : Flag → ℕ} {w : Law} {f E : Flags → ℝ}

namespace RegularRoots
variable (h : RegularRoots P U r w)
include h

lemma refined {b : ℝ} (hready : ∀ p ∈ P, 9 * ((col U p).card+2:ℝ)^2 * v p ≤ (p:ℝ)^(-b))
    (hf : Dominates U E f) (hE : Decreasing U E) (s : ℚ) (hs : Supported w P s) :
    ‖complete w (period P) (squareWeight U r f) s‖ ≤
      (s.den:ℝ)^(-b) * Real.exp (∑ p ∈ P, err U p) * energy U variance E := by
  have hv : ∀ a ∈ U, 0 ≤ variance a := fun _ hi => (h.variance_pos _ hi).le
  have hper : Periodic (squareWeight U r f) (period P) := fun _ _ => square_periodic h.cols r f
  by_cases hd : s.den ∣ period P
  · obtain ⟨χ,hχ⟩ := twist_exists h.primes hd
    have hp' : s.den.primeFactors ⊆ P :=
      fun i hi => (h.primes.mem (Nat.prime_of_mem_primeFactors hi)).mpr
        ((Nat.dvd_of_mem_primeFactors hi).trans hd)
    rw [complete_of_dvd h.primes.pos hper hd]
    simp_rw [hχ.product]
    rw [moment h.primes h.cols]
    let cost := fun p : ℕ => if p ∈ s.den.primeFactors then
      (p:ℝ)^(-b) else err U p
    have hh : ∀ p ∈ P,
        columnNorm U (errorKernel (gram w r χ) variance s.den.primeFactors) p ≤ cost p := by
      intro p hp
      by_cases hb : p ∈ s.den.primeFactors
      · have htw := h.twisted (χ:=χ) hp (fun n _ => (hχ.unit p hp n).le)
          (hχ.local_sum h.primes w p hp (Nat.dvd_of_mem_primeFactors hb))
        simpa only [columnNorm,errorKernel,ite_eq_left hb,cost] using htw.trans (hready p hp)
      have hn : ¬p ∣ s.den := fun hdp => hb (Nat.mem_primeFactors.mpr
        ⟨h.primes _ hp,hdp,s.den_nz⟩)
      simpa only [columnNorm,errorKernel,ite_eq_right hb,notMem_empty,↓reduceIte,
        cost,gram,hχ.trivial p hp hn,err] using h.principal hp
    apply (form_bound h.cols hv hf hf hE hp' hh).trans
    have hfac : ∏ p ∈ s.den.primeFactors, cost p = (s.den:ℝ)^(-b) := by
      have hx := Nat.prod_primeFactors_of_squarefree (h.primes.sqfree.squarefree_of_dvd hd)
      calc
        _ = ∏ p ∈ s.den.primeFactors, (p:ℝ)^(-b) :=
          prod_congr rfl fun _ hp => ite_eq_left hp
        _ = _ := by
          rw [Real.finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (fun _ _ => Nat.cast_nonneg _) _, ← Nat.cast_prod,hx]
    rw [hfac]
    apply mul_le_mul_of_nonneg_right _ (energy_nonneg hv E)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hcost : ∏ p ∈ P \ s.den.primeFactors, (1 + cost p) =
        ∏ p ∈ P \ s.den.primeFactors, (1 + err U p) := prod_congr rfl fun p hp =>
      by simp only [cost,ite_eq_right (mem_sdiff.mp hp).2]
    rw [hcost]
    exact (prod_bound (fun _ _ => err_nn ..)).trans
      (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => err_nn ..)))
  rw [complete_vanish hd hper hs,norm_zero]
  exact mul_nonneg (by positivity) (energy_nonneg hv _)


end RegularRoots
end
end Goldbach.Weights

namespace Goldbach.Triple
open Finset Real Weights
noncomputable section

structure Tight (D : Design) : Prop where
  ready : ∀ p ∈ D.P, 9 * (slots D.k D.x D.B p + 2)^2 * v p ≤ (p:ℝ)^(-(15/16:ℝ))

variable {D : Design} {s : ℚ} {I J : Finset ℕ} {w : Law} {r : Flag → ℕ}
  {X Z V : ℝ} {Q m p : ℕ}

lemma ready_of_power (hp : p.Prime) {x : ℝ} (h : (18*(x+2)^2)^16 ≤ (p:ℝ)) :
    9 * (x+2)^2 * v p ≤ (p:ℝ)^(-(15/16:ℝ)) := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : 18*(x+2)^2 ≤ (p:ℝ)^(1/16:ℝ) := by
    rw [one_div,le_rpow_inv_iff_of_pos (by positivity) h0.le (by norm_num)]
    simpa using (show (18*(x+2)^2)^(↑(16:ℕ):ℝ) ≤ (p:ℝ) by rw [rpow_natCast]; exact h)
  rw [show -(15/16:ℝ) = 1/16-1 by norm_num, Real.rpow_sub_one h0.ne']
  apply le_trans _ (div_le_div_of_nonneg_right he h0.le)
  apply (mul_le_mul_of_nonneg_left (v_le hp) (by positivity : 0 ≤ 9*(x+2)^2)).trans
  exact le_of_eq (by ring)

theorem tight_high (H : Setup D X Z V Q) (T : D.B = highPrimes (log X) D.P) (hx : 30000 ≤ D.x)
    (hk : (18*((D.k:ℝ)+2)^2)^16 ≤ √D.x) : Tight D := by
  constructor
  intro p hp
  apply ready_of_power (D.env.primes _ hp)
  by_cases hb : p ∈ D.B
  · have hh : D.x^40 ≤ (p:ℝ) := by
      rw [T] at hb
      rw [H.logX]; exact (high_min hb).le
    have hx0 := H.x_pos
    have hm : slots D.k D.x D.B p + 2 ≤ 3*D.x := by
      rw [slots,ite_eq_left hb]; linarith [H.kle]
    have hn := slots_nonneg hx0.le D.B D.k p
    calc
      _ ≤ (18*(3*D.x)^2)^16 := by gcongr
      _ = (162^2)^8 * (D.x)^32 := by ring
      _ ≤ D.x^8 * D.x^32 := by gcongr; norm_num; linarith
      _ = D.x^40 := (pow_add _ 8 32).symm
      _ ≤ _ := hh
  simp only [slots,ite_eq_right hb,add_zero]
  exact hk.trans (H.prime_sqrt p hp)

theorem tight (H : Setup D X Z V Q) (T : Tuned m D X Q) (hx : 30000 ≤ D.x)
    (hk : (18*((D.k:ℝ)+2)^2)^16 ≤ √D.x) : Tight D :=
  tight_high H T.high hx hk

lemma Tight.decay (H : Tight D) (hd : Disjoint I J)
    (hi : I.card ≤ D.k) (hj : J.card ≤ D.h) (hw : D.Works I J r w)
    (s : ℚ) (hc : Supported w D.P s) :
    ‖complete w (period D.P) (D.weight I J r) s‖ ≤
      2 * D.normal I J * (s.den:ℝ)^(-(15/16:ℝ)) := by
  have hf := D.fits hi hj
  have hh := D.main_bounds hd
  have ready : ∀ p ∈ D.P,
      9 * ((col (D.FlagsAt I J) p).card+2:ℝ)^2 * v p ≤ (p:ℝ)^(-(15/16:ℝ)) := by
    intro p hp
    have hv := v_pos (D.env.primes _ hp)
    apply le_trans _ (H.ready p hp)
    have hcol := hf.card _ hp
    gcongr
  have h := (show RegularRoots _ _ _ _ from hw).refined ready hh.dom hh.mono s hc
  rw [hh.total] at h
  apply h.trans
  have he : exp (∑ p ∈ D.P, err (D.FlagsAt I J) p) ≤ 2 := by
    linarith [D.env.exp_bound hf]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (s.den:ℝ)^(-(15/16:ℝ)))) (D.normal_pos ..).le).trans_eq (by ring)

end
end Goldbach.Triple
