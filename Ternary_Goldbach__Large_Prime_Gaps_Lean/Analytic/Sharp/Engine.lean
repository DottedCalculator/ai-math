import Analytic.Sharp.Supply
import Analytic.Sharp.Rows
import Analytic.Triple.Engine
import Goldbach.Sharp.Statement

/-! # Counts with an arbitrarily small fixed logarithmic loss -/
namespace Goldbach.Sharp
open Filter Real Finset Asymptotics Weights Triple _root_.Goldbach.Fourier
noncomputable section

def Engine (p : ℕ) (ν : ℝ) : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ N : ℕ, Target X N → ∀ d A : ℕ, Step K d A → (A:ℝ) ≤ H X →
      Classes N A (Sharp.wheel p (log X) A) ⌊shiftFraction*log X⌋₊ (positions d K) →
      ∀ R : ℝ, R < d →
      ∃ g : ℕ, d ∣ g ∧ d ≤ g ∧ g ≤ A ∧ g ∣ A ∧
        Triples X R (quantity ν X) N g (fun _ _ _ => True)

variable {k K p A v : ℕ} {ν X : ℝ}

lemma negligible (p : ℕ) {U a : ℝ} (hu : 0 < U) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, U * exp (-70*Sharp.step p x) ≤ a := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp (step_top p)
  filter_upwards [(step_top p).eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (show 0 < a/U by positivity))] with x hx h
  have he : exp (-Sharp.step p x) < a/U := h
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith :
      -70*Sharp.step p x ≤ -Sharp.step p x)) hu.le).trans (by linarith [(lt_div_iff₀ hu).mp he])

lemma grid_bound_any {D : ℕ} (h : Dimensions X D (Sharp.wheel p (log X) A) v)
    (hc : Cutoff p (log X)) (hlog : log (Sharp.wheel p (log X) A) ≤ 8*Sharp.step p (log X)) :
    X ≤ ((32*v:ℕ):ℝ) * exp (12*Sharp.step p (log X)) := by
  let u := Sharp.step p (log X)
  have hq : 0 < (Sharp.wheel p (log X) A:ℝ) := by exact_mod_cast h.mod_pos
  have he := (log_le_iff_le_exp hq).mp hlog
  have hc' : 40 ≤ exp (4*u) := by
    have : 12 ≤ u := hc.big
    linarith [add_one_le_exp (4*u)]
  apply h.grid.trans
  rw [mul_comm _ (↑(32*v:ℕ):ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul hc' he hq.le (exp_pos _).le).trans_eq
    (by rw [←exp_add]; unfold u; congr 1; ring)

lemma grid_bound (h : Dimensions X A (Sharp.wheel p (log X) A) v)
    (hc : Cutoff p (log X)) (ha : 0 < A) (hh : (A:ℝ) ≤ log X ^ 4) :
    X ≤ ((32*v:ℕ):ℝ) * exp (12*Sharp.step p (log X)) := by
  exact grid_bound_any h hc (hc.mod_log ha hh)

lemma gain (h : X ≤ ((32*v:ℕ):ℝ)*exp (12*Sharp.step p (log X)))
    (hl : 400*Sharp.step p (log X) ≤ Sharp.cost ν (log X))
    (he : 2*exp (-70*Sharp.step p (log X)) ≤ signalBound k K)
    (hp : 0 < Sharp.step p (log X)) :
    2*quantity ν X*trimLevel p (log X)^3 ≤ signalBound k K * ((32*v:ℕ):ℝ) := by
  let a := Sharp.step p (log X)
  let m := ((32*v:ℕ):ℝ)
  let b := Sharp.cost ν (log X)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hb : 400*a ≤ b := hl
  have ha : 0 < a := hp
  change 2*(X*exp (-b))*exp (100*a)^3 ≤ signalBound k K*m
  calc
    _ ≤ 2*(m * exp (12*a)*exp (-b))*exp (100*a)^3 := by gcongr
    _ = (2*exp (12*a-b+3*(100*a)))*m := by
      rw [exp_add,exp_sub,exp_neg,show exp (3*(100*a)) = exp (100*a)^3 by
        simpa using exp_nat_mul (100*a) 3]
      ring
    _ ≤ 2*exp (-70*a)*m := by gcongr; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right he hm

theorem engine (hap : SmallModulusPNT) (hp : 2 ≤ p) (hp' : ν+2 ≤ p) :
    Sharp.Engine p ν := by
  obtain ⟨k,L,hk,hL,design⟩ := supply hp
  have hk' : 0 < k := by omega
  obtain ⟨K,hK,_,hsel⟩ := graph_selection (2*k)
  obtain ⟨t,C,U,ha⟩ := admittance (show 0 < 2*k by omega) K
  have hu := ha.pos
  let δ := 1/(4*U)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*U ≤ 1/4 := by unfold δ; field_simp; exact le_rfl
  have htheta : 0 < threshold k / 2 := by unfold threshold; positivity
  have hsb := signalBound_pos (show 0 < 2*k by omega) K
  refine ⟨K,hK,?_⟩
  filter_upwards [hap,design,small_powers hL,H_upper,large_logs,
    tendsto_log_atTop.eventually (quiet_eventually hδ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (24*U)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (t:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 30000),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 400),
    tendsto_log_atTop.eventually (tendsto_sqrt_atTop.eventually
      (eventually_ge_atTop ((18*((k:ℝ)+2)^2)^16))),
    tendsto_log_atTop.eventually (negligible p hu htheta),
    tendsto_log_atTop.eventually (negligible p zero_lt_two hsb)]
    with X hAP hd hc hh hlogs hq hw ht hx hxl hk₁ hn htiny N hN d A S hA H R hr
  have hpos : 0 < A := (Nat.mul_pos S.pos (show 0 < K by omega)).trans_le S.size
  obtain ⟨D,heq,hh',high,price,Hs⟩ := hd A hpos hA
  have hmod : A ∣ Sharp.wheel p (log X) A := dvd_mul_right ..
  have hsmall := Nat.le_of_dvd Hs.qpos hmod
  have dims := dimensions Hs hsmall
  have hD := tight_high Hs high (by rwa [Hs.logX]) (by rwa [Hs.logX,heq])
  have hroom := room Hs dims hD hc hδ hu (by rwa [Hs.logX]) he (by rwa [Hs.logX])
  have hle := ht.trans (Hs.logX.symm.trans_le (covers_x Hs))
  have cut : Cutoff p (log X) := Hs.logX ▸ price.cutoff
  have hg := grid_bound dims cut hpos (hA.trans hh)
  have htr : Trim D X (exp (L X)) (scale X) δ U _ p :=
    ⟨hroom,price,by rwa [Hs.logX],by rwa [Hs.logX,heq]⟩
  have hM : 0 < quantity ν X := mul_pos Hs.X_pos (exp_pos _)
  have hbound := Sharp.gain hg (cost_large hp' cut.pos hxl hlogs.2.2.1) htiny cut.positive
  rw [←hh'] at H
  exact Sharp.choose S hK Hs hA hmod hsmall hAP hN H dims htr
    (by rwa [heq] : Admits (2*D.k) K t C U) (by rwa [heq]) hle hM
    (by rw [heq,Hs.logX]; exact hbound) hr

end
end Goldbach.Sharp
