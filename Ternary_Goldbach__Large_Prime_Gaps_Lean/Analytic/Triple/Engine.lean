import Analytic.Triple.Step

/-! # Uniformity in the dilation and the target -/
namespace Goldbach.Triple
open Filter Real Finset Asymptotics Weights _root_.Goldbach.Fourier
noncomputable section

def AtScale (K : ℕ) (X M : ℝ) : Prop :=
  ∀ N : ℕ, Target X N → ∀ d A : ℕ, Step K d A → (A:ℝ) ≤ H X →
    Classes N A (wheel (log X) A) ⌊shiftFraction*log X⌋₊ (positions d K) →
    ∀ R : ℝ, R < d →
    ∃ g : ℕ, d ∣ g ∧ d ≤ g ∧ g ≤ A ∧ g ∣ A ∧
      Triples X R M N g (fun _ _ _ => True)

def Engine : Prop :=
  ∃ (K : ℕ) (M : ℝ → ℝ), 2 ≤ K ∧ NearLinear M ∧
    ∀ᶠ X : ℝ in atTop, AtScale K X (M X)

variable {D : Design} {X Z V δ U : ℝ} {q k K A v : ℕ} {L : ℝ → ℝ}

lemma cost_floor (H : Setup D X Z V q) : 1 ≤ exp (capLog D.k D.x) := by
  have hp := H.x_pos
  have hl : 0 < log D.x := by linarith [H.logx]
  exact one_le_exp (by unfold capLog; positivity)

lemma covers_x (H : Setup D X Z V q) : D.x ≤ V := by
  apply le_trans _ H.room_cap
  exact (by linarith [H.x_pos] : D.x ≤ 8*D.x).trans
    (le_mul_of_one_le_right (by linarith [H.x_pos]) (cost_floor H))

lemma covers_mod (H : Setup D X Z V q) : (q:ℝ) ≤ V := by
  apply le_trans _ H.room
  have hh : (q:ℝ) ≤ 10000*(q:ℝ)*D.x := by nlinarith [H.huge,H.hq]
  exact hh.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hh) (cost_floor H))

lemma small_powers (hL : L =o[atTop] log) :
    ∀ᶠ X : ℝ in atTop, exp (L X)^256 ≤ scale X := by
  filter_upwards [subpower_constant (hL.const_mul_left (256:ℝ)) zero_lt_one]
    with X hx
  rw [←exp_nat_mul]
  simpa using hx

lemma room (H : Setup D X Z V q) (h : Dimensions X A q v) (hD : Tight D)
    (hc : V^256 ≤ Z) (hδ : 0 < δ) (hu : 0 < U) (ht : Quiet D.x δ)
    (he : δ*U ≤ 1/4) (he' : 24*U ≤ D.x) :
    Room D X Z V v δ U := by
  have hV := (by linarith [H.huge] : 1 ≤ D.x).trans (covers_x H)
  have hz := H.Z_pos
  refine ⟨hD,h.residual H,(mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans
    (h.min_size H),(pow_le_pow_right₀ hV (by decide)).trans hc,hδ,hu,ht,?_,by linarith⟩
  have h₁ : 6/Z * U ≤ 1/4 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hz (by norm_num)]
    linarith [H.x_le]
  rw [add_mul]
  linarith

def solutions (k K : ℕ) (L : ℝ → ℝ) (X : ℝ) :=
  X / exp (4*L X + log (80/signalBound k K))

lemma many_solutions (k K : ℕ) (hL : L =o[atTop] log) :
    NearLinear (solutions k K L) :=
  nearLinear_of_log_loss ((hL.const_mul_left 4).add
    (isLittleO_const_left.mpr (Or.inr normLogTop)))

lemma required_count (H : Setup D X Z (exp (L X)) q) (hk : 0 < k)
    (h : Dimensions X A q v) (K : ℕ) :
    2*solutions k K L X * exp (L X)^3 ≤ signalBound k K * ((32*v:ℕ):ℝ) := by
  have hs := signalBound_pos hk K
  have he := covers_mod H
  have hx : X ≤ 40*exp (L X)*((32*v:ℕ):ℝ) := h.grid.trans (by gcongr)
  have h4 : exp (4*L X) = exp (L X)^4 := by simpa using exp_nat_mul (L X) 4
  rw [solutions,exp_add,h4,exp_log (by positivity)]
  field_simp
  linarith only [hx]

theorem engine (hap : SmallModulusPNT) : Engine := by
  obtain ⟨k,L,hk,hL,design⟩ := tuned_designs 2
  have hk' : 0 < k := by omega
  obtain ⟨K,hK,_,hsel⟩ := graph_selection k
  obtain ⟨t,C,U,ha⟩ := admittance hk' K
  have hu := ha.pos
  let δ := 1/(4*U)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*U ≤ 1/4 := by unfold δ; field_simp; exact le_rfl
  refine ⟨K,solutions k K L,hK,many_solutions _ _ hL,?_⟩
  filter_upwards [hap,design,small_powers hL,
    tendsto_log_atTop.eventually (quiet_eventually hδ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (24*U)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (t:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 30000),
    tendsto_log_atTop.eventually (tendsto_sqrt_atTop.eventually
      (eventually_ge_atTop ((18*((k:ℝ)+2)^2)^16)))]
    with X hp hd hc hq hw ht hx hk₁ N hn d A S hA H R hr
  have hpos : 0 < A := (Nat.mul_pos S.pos (show 0 < K by omega)).trans_le S.size
  obtain ⟨D,heq,hh,tune,Hs⟩ := hd A hpos hA
  have hmod : A ∣ wheel (log X) A := dvd_mul_right ..
  have hsmall := Nat.le_of_dvd Hs.qpos hmod
  have dims := dimensions Hs hsmall
  have hD := tight Hs tune (by rwa [Hs.logX]) (by rwa [Hs.logX,heq])
  have hroom := room Hs dims hD hc hδ hu (by rwa [Hs.logX]) he (by rwa [Hs.logX])
  have hle := ht.trans (Hs.logX.symm.trans_le (covers_x Hs))
  have hM : 0 < solutions k K L X := div_pos Hs.X_pos (exp_pos _)
  rw [←hh] at H
  exact S.choose hK Hs hA hmod hsmall hp hn H dims hroom (by rwa [heq] : Admits D.k K t C U)
    (by rwa [heq]) hle hM (by rw [heq]; exact required_count Hs hk' dims K) hr

end
end Goldbach.Triple
