import Analytic.Weights.Supply
import Goldbach.Strings.Mark

/-! # Finding a positive-mass string on a progression -/
namespace Goldbach.Strings
open Finset Weights _root_.Goldbach.Fourier
noncomputable section

variable {D : Design} {X Z V c : ℝ} {Q a d A m : ℕ} {σ : Side} {S T : Finset ℕ}

theorem counts (W : Row D X Z V Q σ a d A S T) (h : Tuned m D X Q) :
    Counts σ A m T W.raw.normalize := by
  refine ⟨Mass.normalize_total W.raw_pos,?_,?_⟩
  · rw [W.raw_avg,le_div_iff₀ W.raw_pos,W.raw_total]
    have hlo := sum_le_sum (s:=W.I) (fun i hi => W.prime_term hi)
    rw [sum_const,nsmul_eq_mul,W.card,sum_comm] at hlo
    have hu : (∑ t ∈ Ioc W.l W.h, ∑ i ∈ W.I,
        W.wt t * theta ((W.coordinate i).val t)) ≤
        D.x * (∑ t ∈ Ioc W.l W.h, W.wt t * (↑(primesAt σ (W.L.val t) T).card:ℝ)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      rw [←mul_sum,mul_left_comm D.x]
      exact mul_le_mul_of_nonneg_left (W.theta_count ht) (W.wt_nonneg _)
    have hpos := W.volume_pos
    have hs := W.setup.x_pos
    apply le_of_mul_le_mul_left _ hs
    have h₁ := mul_le_mul_of_nonneg_right h.push hpos.le
    have h₂ := mul_le_mul_of_nonneg_left W.bounds.2
      (by positivity : 0 ≤ D.x*((m:ℝ)+2))
    linarith only [hlo,hu,h₁,h₂,mul_le_mul_of_nonneg_right W.setup.kle hpos.le,
      mul_pos hpos hs,show 0 ≤ (m:ℝ)*D.x*W.volume by positivity]
  rw [W.raw_avg,div_mul_eq_mul_div,div_le_iff₀ W.raw_pos,one_mul,W.raw_total]
  exact W.leakage

def cap (k : ℕ) (X V : ℝ) := V/X*(scaleK k:ℝ)^3

structure Selected (σ : Side) (X Z V c : ℝ) (k Q a : ℕ)
    (U : Finset ℕ) (μ : Mass) : Prop where
  band : μ.On (fun n => σ.band X n ∧ n ≡ a [MOD Q])
  block : μ.On (Block σ (c * H X) U)
  atom : μ.Cap (cap k X V)
  dominated : ∃ ν, regular ν Q Z 18 ∧ TestMass μ ν (scaleK k)

lemma select (H : Setup D X Z V Q) (tune : Tuned m D X Q) (hap : APAt X)
    (F : RowFrame S d A Q) (hd : A ∣ Q) (ha : (A:ℝ) ≤ Goldbach.H X)
    (hsep : Apart S (c * Goldbach.H X)) (hr : c * Goldbach.H X < A)
    (hT : T ⊆ S) (ht : T.card = D.k) (hs : Sparse A Q a D.h) (hall : Allowed σ Q a T) :
    ∃ U ⊆ T, U.card = m ∧ ∃ μ, Selected σ X Z V c D.k Q a U μ := by
  obtain ⟨r,hroot⟩ := roots_exist (L:=start a Q H.qpos) D.env.primes H.noQ (2*A)
  let W : Row D X Z V Q σ a d A S T :=
    ⟨H,hap,F,Nat.le_of_dvd H.qpos hd,hd,ha,hT,ht,hs,hall,r,hroot⟩
  have hsize : (A:ℝ) ≤ X/100 := by linarith [ha.trans H.span,H.roomZ,H.X_pos]
  obtain ⟨U,hU,hmark⟩ := (counts W tune).mark
    (fun x hx => (W.sample.band x hx).ge hsize)
    (fun _ h => F.bound _ (hT h))
    (fun _ h _ h' => hsep _ (hT h) _ (hT h')) hr
  rw [ht] at hmark
  have hk := scaleK_pos (show 0 < D.k by have := H.kpos; omega)
  have hp : 0 < (scaleK D.k:ℝ)^3 := by positivity
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hU
  obtain ⟨hn,hdom⟩ := Mass.reweight hp hmark
  refine ⟨U,h₁,h₂,(W.raw.normalize.restrict (Block σ (c*Goldbach.H X) U)).normalize,?_,
    W.raw.normalize.restrict_on _,Mass.restrict_cap hp hmark W.raw_cap,
    W.raw.normalize,W.raw_regular,?_,hn,hdom⟩
  · intro i hi
    have he := (Mass.mem_restrict.mp hi).1
    exact ⟨W.sample.band i he,W.sample.residue i he⟩
  exact fun _ h => (Mass.mem_restrict.mp h).1

theorem both (H : Setup D X Z V Q) (tune : Tuned m D X Q) (hap : APAt X)
    (F : RowFrame S d A Q) (hd : A ∣ Q) (ha : (A:ℝ) ≤ Goldbach.H X)
    (hsep : Apart S (c * Goldbach.H X)) (hr : c * Goldbach.H X < A)
    (hsize : size m D.k ≤ S.card) {b : ℕ}
    (hs : Sparse A Q a D.h) (hall : Allowed .first Q a S)
    (hs' : Sparse A Q b D.h) (hall' : Allowed .second Q b S) :
    ∃ U ⊆ S, U.card = m ∧ (∃ μ, Selected .first X Z V c D.k Q a U μ) ∧
      (∃ ν, Selected .second X Z V c D.k Q b U ν) := by
  apply common_mark hsize
  · exact fun _ h h' => select H tune hap F hd ha hsep hr h h' hs (hall.subset h)
  exact fun _ h h' => select H tune hap F hd ha hsep hr h h' hs' (hall'.subset h)

end
end Goldbach.Strings
