import Analytic.Third
import Analytic.PreSieve
import Goldbach.Wheel

/-!
# Reduction to one-dimensional sieve estimates

These are the inputs still to be supplied by divisor weights. No statement
about an additive representation, a gap or a two-row mixing estimate
appears in the hypotheses. The same Q is used for all three primes.
-/
namespace Goldbach.Fourier
open Filter Asymptotics Real Finset
noncomputable section

def RowWeights (X Z V C : ℝ) (k D Q J : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (σ : Side) (a : ℕ) (T : Finset ℕ), T ⊆ S → T.card = k →
    Sparse D Q a J → Allowed σ Q a T →
      ∃ μ, Sample σ X (V / X) D Q a T μ ∧ regular μ Q Z C

def FewNeighbours (Q J : ℕ) (R : ℝ) : Prop :=
  ∀ a : ℕ, (roughOffsets Q a (2*⌊R⌋₊+1)).card ≤ J

def ThirdWeights (X Z V η : ℝ) (Q J : ℕ) : Prop :=
  ∀ (P : Line), P.Q = Q → P.A < Q → P.A.Coprime Q →
    ∀ R : ℝ, 0 ≤ R → R ≤ H₀ X → FewNeighbours Q J R →
      ∃ W, Minorant X Z R V η P W

/-- Two one-variable tasks. The dependence of the thresholds on the
fixed Bessel tolerance η is allowed. A single subpower bound V = exp L
serves both tasks, by increasing it if necessary. -/
def WeightEstimates : Prop :=
  ∃ (k : ℕ) (b C : ℝ) (L : ℝ → ℝ), 2 ≤ k ∧ 0 < b ∧ 0 < C ∧ L =o[atTop] log ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, APAt X →
      ∀ (d D : ℕ) (S : Finset ℕ), Frame S d D → (D:ℝ) ≤ H X →
        let Q := wheel (log X) D
        let J := ⌊b*log X⌋₊
        RowWeights X (scale X) (exp (L X)) C k D Q J S ∧
        ThirdWeights X (scale X) (exp (L X)) η Q J

variable {X Z V C K η M c : ℝ} {k D Q J : ℕ} {S : Finset ℕ}

theorem sieve_from_weights (mar : Margins X Z) (hap : APAt X) (hq : (Q:ℝ) ≤ X/100)
    (cov : Cover D Q J k) (hk : 2 ≤ k) (hK : RowConstant K) (hC : 0 < C)
    (hη : 0 < η) (hcost : η * ((k:ℝ)^3 * (C*K)) ≤ 1/8)
    (hv : 0 < V) (hcap : V * (k:ℝ)^3 ≤ Z) (hM : M * ((V/X*(k:ℝ)^3) * V) ≤ 1/4)
    (hc : 0 ≤ c * H₀ X) (hc' : c * H₀ X ≤ H₀ X)
    (few : FewNeighbours Q J (c * H₀ X))
    (hr : RowWeights X Z V C k D Q J S) (ht : ThirdWeights X Z V η Q J) :
    Nonempty (Sieve X c M k D S) := by
  have hx := mar.Xpos
  let ok : Side → ℕ → Mass → Prop :=
    fun σ a μ => μ.On (fun x => σ.band X x ∧ x ≡ a [MOD Q]) ∧
      μ.Cap (V/X) ∧ regular μ Q Z C
  refine ⟨⟨Q,J,cov,V/X,V,by positivity,hv,hM,ok,?_,?_⟩⟩
  · intro σ a T hs hcard hsparse ha
    obtain ⟨μ,hμ,hreg⟩ := hr σ a T hs hcard hsparse ha
    exact ⟨μ,hμ,fun i hi => ⟨hμ.band _ hi,hμ.residue _ hi⟩,hμ.cap,hreg⟩
  intro a b N hN hj μ ν ho ho' f g hf hg
  let P := ThirdLine Q a b N cov.pos
  obtain ⟨W,hw⟩ := ht P rfl (Nat.mod_lt _ cov.pos) (third_class cov.pos hj)
    (c * H₀ X) hc hc' few
  have cap : ∀ ρ ω : Mass, TestMass ρ ω k → ω.Cap (V/X) → ρ.Cap (Z/X) := by
    intro ρ ω ht hbound x hx'
    have hd := ht.dom (fun n => if n = x then 1 else 0)
      (fun n => by split <;> norm_num)
    simp only [Mass.avg,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left hx',
      ite_eq_left (ht.subset hx')] at hd
    apply hd.trans
    calc
      _ ≤ (k:ℝ)^3 * (V/X) := mul_le_mul_of_nonneg_left (hbound _ (ht.subset hx')) (by positivity)
      _ = V*(k:ℝ)^3 / X := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hcap hx.le
  exact mix_of_minorant mar hap cov.pos hq hN hK hC ho.2.2 ho'.2.2 hf hg
    (cap f μ hf ho.2.1) (cap g ν hg ho'.2.1)
    (fun x h => ho.1 x (hf.subset h)) (fun y h => ho'.1 y (hg.subset h)) hη.le hcost hw

lemma normLogTop : Tendsto (norm ∘ Real.log) atTop atTop :=
  tendsto_atTop_mono (fun x => le_trans (le_abs_self (log x)) (Real.norm_eq_abs _).symm.le) tendsto_log_atTop

lemma subpower_constant {L : ℝ → ℝ} (hl : L =o[atTop] log) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, exp (L X) * a ≤ scale X := by
  have h : (fun X => L X + log a) =o[atTop] log :=
    hl.add (isLittleO_const_left.mpr (Or.inr (normLogTop)))
  filter_upwards [h.bound (show (0:ℝ)<1/16384 by norm_num), eventually_gt_atTop (1:ℝ)]
    with X hh hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (log_pos hx)] at hh
  rw [scale,Real.rpow_def_of_pos (by linarith : 0 < X)]
  calc
    _ = exp (L X + log a) := by rw [exp_add,exp_log ha]
    _ ≤ _ := exp_le_exp.mpr (by linarith [le_abs_self (L X + log a)])

lemma cost_small {L : ℝ → ℝ} (hl : L =o[atTop] log) (k : ℕ) :
    (fun X => 2*L X + log (4*(k:ℝ)^3)) =o[atTop] log :=
  (hl.const_mul_left 2).add (isLittleO_const_left.mpr (Or.inr normLogTop))

lemma cost_identity {k : ℕ} (hk : 0 < k) (X L : ℝ) (hx : 0 < X) :
    X / exp (2*L + log (4*(k:ℝ)^3)) * (exp L/X * (k:ℝ)^3 * exp L) = 1/4 := by
  rw [exp_add,exp_log (by positivity), two_mul,exp_add]
  field_simp

lemma wheel_light {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, δ * H X ≤ D → (D:ℝ) ≤ H X →
      (wheel (log X) D : ℝ) ≤ X / 100 := by
  filter_upwards [wheel_subpower hd (show (0:ℝ)<1/2 by norm_num),
    eventually_ge_atTop (10000:ℝ)] with X h hx D hl hu
  apply (h _ hl hu).trans
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  constructor <;> nlinarith

lemma frame_dvd_D {τ δ : ℝ} {d : ℕ} (hk : 2 ≤ k) (F : Admissible X τ δ k d D S) : d ∣ D := by
  have hcard : 2 ≤ S.card := by
    rw [F.count]
    unfold cliqueSize ramseySize
    have help (r : ℕ) (hr : 0 < r) : ∀ n, n ≤ fanSize r n := by
      intro n
      induction n with
      | zero => simp [fanSize]
      | succ n ih =>
        rw [fanSize]
        have := Nat.le_mul_of_pos_left (fanSize r n) hr
        omega
    exact hk.trans ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans (help _ Fintype.card_pos _))
  obtain ⟨a,ha,b,hb,hab,_⟩ := first_two hcard
  have he : (a,b) ∈ edges S := mem_edges.mpr ⟨ha,hb,hab⟩
  exact (F.toFrame.dvd_width he).trans (F.divides _ he)

theorem reduce_weights (hap : SmallModulusPNT) (h : WeightEstimates) :
    SieveEstimates := by
  obtain ⟨k,b,C,L,hk,hb,hC,hL,hw⟩ := h
  have hk' : 0 < k := by omega
  obtain ⟨K,hK⟩ := rowConstant_exists
  obtain ⟨τ,ht,ht',cov⟩ := Analytic.cover_frames k hk hb
  obtain ⟨c₀,hc₀,hR⟩ := third_screen (fun _ => Analytic.cutoff_bound) b hb
  let η := 1/8 / ((k:ℝ)^3*(C*K))
  have hkpos := hK.1
  have hη : 0 < η := by unfold η; positivity
  have hcost : η * ((k:ℝ)^3*(C*K)) ≤ 1/8 := (div_mul_cancel₀ _ (by positivity)).le
  refine ⟨k,τ,hk,ht,ht',?_⟩
  intro δ hd
  let c := min (min 1 c₀) (δ/2)
  have hc : 0 < c := by unfold c; positivity
  have hcd : c ≤ δ/2 := min_le_right ..
  have hc1 : c ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hcc : c ≤ c₀ := (min_le_left ..).trans (min_le_right ..)
  refine ⟨c,_,hc,by linarith,cost_small hL k,?_⟩
  filter_upwards [hap,margins_eventually,hw η hη,cov δ hd,hR,wheel_light hd,
    subpower_constant hL (show 0 < (k:ℝ)^3 by positivity),
    tendsto_H.eventually (eventually_gt_atTop 0),tendsto_H₀.eventually (eventually_gt_atTop 0)]
    with X hAP mar weights hcov hf hlight hcap hh hh₀ d D S hF
  have hsmall : (D:ℝ) ≤ H X := hF.upper.trans (mul_le_of_le_one_left hh.le ht')
  have hbig : δ * H X ≤ (D:ℝ) := by
    have hp := hF.Dpos
    exact hF.lower.trans (Nat.cast_le.mpr (Nat.le_of_dvd hp (frame_dvd_D hk hF)))
  obtain ⟨hr,htw⟩ := weights hAP d D S hF.toFrame hsmall
  have hfew : FewNeighbours (wheel (log X) D) ⌊b*log X⌋₊ (c * H₀ X) := by
    intro a
    apply le_trans _ (hf _ a (dvd_mul_left _ D))
    apply card_le_card
    exact filter_subset_filter _ (range_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hcc hh₀.le))) 1))
  exact sieve_from_weights mar hAP (hlight D hbig hsmall) (hcov _ _ _ hF) hk hK hC hη
    hcost (exp_pos _) hcap (cost_identity hk' _ _ mar.Xpos).le (by positivity)
    (mul_le_of_le_one_left hh₀.le hc1) hfew hr htw

end
end Goldbach.Fourier
