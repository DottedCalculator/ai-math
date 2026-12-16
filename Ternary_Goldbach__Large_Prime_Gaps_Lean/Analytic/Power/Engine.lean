import Analytic.Power.Rows
import Analytic.Sharp.Engine

/-! # Uniform estimates for every admissible system of offsets -/
namespace Goldbach.Power
open Filter Real Finset Asymptotics Weights Triple Sharp _root_.Goldbach.Fourier
noncomputable section

def Engine (p b : ℕ) (ν : ℝ) :=
  ∃ k : ℕ, 0 < k ∧ ∀ K : ℕ, ∀ᶠ X : ℝ in atTop,
    ∀ N : ℕ, Target X N → 2 ≤ N → ∀ A D G : ℕ, A ∣ D → (A:ℝ) ≤ H X →
      Permissible p (log X) D →
      ∀ (S : Finset ℕ) (E : Finset Route), S.card ≤ K+1 → Grid k b G S E →
      RowFrame S 1 A (Sharp.wheel p (log X) D) →
      (∀ e ∈ E, e.g^b ∣ D) → (∀ e ∈ E, N ≡ 3 [MOD e.g^b]) →
      Accepted N b A (Sharp.wheel p (log X) D) ⌊shiftFraction*log X⌋₊ S E →
      ∀ R : ℝ, Strings.Apart S R → R < A →
        ∃ e ∈ E, Triples X R (quantity ν X) N e.g (Congruences b e.g)

variable {p b : ℕ} {ν : ℝ}

theorem engine (hb : 0 < b) (hap : SmallModulusPNT) (hp : 2 ≤ p) (hp' : ν+2 ≤ p) :
    Power.Engine p b ν := by
  obtain ⟨k,L,hk,hL,design⟩ := supply_any hp
  have hk' : 0 < k := by omega
  refine ⟨2*k,by omega,?_⟩
  intro K
  obtain ⟨t,C,U,ha⟩ := admittance (show 0 < 2*k by omega) K
  have hu := ha.pos
  let δ := 1/(4*U)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*U ≤ 1/4 := by unfold δ; field_simp; exact le_rfl
  have htheta : 0 < threshold k / 2 := by unfold threshold; positivity
  have hsb := signalBound_pos (show 0 < 2*k by omega) K
  filter_upwards [hap,design,small_powers hL,large_logs,
    tendsto_log_atTop.eventually (quiet_eventually hδ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (24*U)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (t:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 30000),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 400),
    tendsto_log_atTop.eventually (tendsto_sqrt_atTop.eventually
      (eventually_ge_atTop ((18*((k:ℝ)+2)^2)^16))),
    tendsto_log_atTop.eventually (negligible p hu htheta),
    tendsto_log_atTop.eventually (negligible p zero_lt_two hsb)]
    with X hAP hd hc hlogs hq hw ht hx hxl hk₁ hn htiny
      N hN hN₂ A Y G hAY hA hY S E hS hG hF hdiv hN' H R hsep hr
  obtain ⟨D,heq,hh',high,price,Hs⟩ := hd Y hY
  have hmod : A ∣ Sharp.wheel p (log X) Y := hAY.trans (dvd_mul_right ..)
  have hsmall := Nat.le_of_dvd Hs.qpos hmod
  have dims := dimensions Hs hsmall
  have hD := tight_high Hs high (by rwa [Hs.logX]) (by rwa [Hs.logX,heq])
  have hroom := room Hs dims hD hc hδ hu (by rwa [Hs.logX]) he (by rwa [Hs.logX])
  have hle := ht.trans (Hs.logX.symm.trans_le (covers_x Hs))
  have cut : Cutoff p (log X) := Hs.logX ▸ price.cutoff
  have hg := grid_bound_any dims cut hY.bound
  have htr : Trim D X (exp (L X)) (scale X) δ U _ p :=
    ⟨hroom,price,by rwa [Hs.logX],by rwa [Hs.logX,heq]⟩
  have hM : 0 < quantity ν X := mul_pos Hs.X_pos (exp_pos _)
  have hbound := Sharp.gain hg (cost_large hp' cut.pos hxl hlogs.2.2.1) htiny cut.positive
  rw [←hh'] at H
  exact Power.choose Hs hA hb (G:=G) (by rwa [heq]) hF hS hsmall hAP hN hN₂
    (fun e he => (hdiv e he).trans (dvd_mul_right ..)) hN' H dims htr
    (by rwa [heq] : Admits (2*D.k) K t C U) hle hM
    (by rw [heq,Hs.logX]; exact hbound) hsep hr

end
end Goldbach.Power
