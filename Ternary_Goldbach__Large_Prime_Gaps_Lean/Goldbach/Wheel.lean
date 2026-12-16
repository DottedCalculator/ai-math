import Goldbach.Parameters

/-! # Uniform window sieve for the third prime and size of the common modulus -/

namespace Goldbach
open Finset Filter Real Asymptotics
noncomputable section

def roughOffsets (Q a n : ℕ) := (range n).filter (fun j => Q.Coprime (a+j))

/-- Partition an arbitrary interval into blocks of length u. -/
theorem rough_interval {u Q : ℕ} (a n : ℕ) (hu : 1 < u) (hq : primorial u ∣ Q)
    (hs : CutoffBound u (17 * (u:ℝ) / log u)) :
    ((roughOffsets Q a n).card:ℝ) ≤ 17 * ((n:ℝ) + u) / log u := by
  let T := fun i => roughOffsets Q (a+u*i) u
  have hb : ∀ i : ℕ, ((T i).card:ℝ) ≤ 17 * (u:ℝ) / log u := by
    intro i
    apply hs (fun p => minusMod p 0 (a+u*i)) _ (filter_subset ..)
    intro j hj p hp hpu he
    have hc : Q.Coprime (a + u*i + j) := (mem_filter.mp hj).2
    have hd := (hp.dvd_primorial_iff.mpr hpu).trans hq
    apply hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
    rw [add_comm,← Nat.modEq_zero_iff_dvd]
    exact (he.add_right _).trans (minusMod_spec hp.pos _ _)
  have hu0 : 0 < u := by omega
  let U := range (n/u+1)
  have hsub : roughOffsets Q a n ⊆ U.biUnion (fun i => (T i).image (u*i+·)) := by
    intro j hj
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    have h := Nat.div_add_mod j u
    have hh : a + u * (j/u) + j%u = a+j := by rw [add_assoc,h]
    refine mem_biUnion.mpr ⟨j/u,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hj).le)),mem_image.mpr ⟨j%u,?_,h⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hu0),hh.symm ▸ hc⟩
  apply (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ U, 17 * (u:ℝ) / log u :=
      sum_le_sum fun i _ => (Nat.cast_le.mpr card_image_le).trans (hb i)
    _ = 17 * ((↑(n/u):ℝ)*u+u) / log u := by
      rw [sum_const,nsmul_eq_mul,show U = range (n/u+1) from rfl,card_range]
      push_cast; ring
    _ ≤ _ := by
      have hmul : (↑(n/u):ℝ) * u ≤ n := by exact_mod_cast Nat.div_mul_le_self n u
      exact div_le_div_of_nonneg_right (by gcongr) (log_natCast_nonneg _)

def wheelLoss (x : ℝ) := 2 * log x + 4 * (x / log x ^ 2)

lemma SizeData.wheel_bound {x : ℝ} {D : ℕ} (h : SizeData x D) :
    log (wheel x D) ≤ wheelLoss x := by
  have hp := h.pos
  have hpr := primorial_pos (screen x)
  have he : (primorial (screen x):ℝ) ≤ (4:ℝ)^(screen x) := by
    exact_mod_cast primorial_le_four_pow (screen x)
  have hlog := log_le_log (by positivity) he
  rw [Real.log_pow] at hlog
  rw [wheel,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  apply add_le_add h.log_D
  apply hlog.trans
  rw [mul_comm]
  exact mul_le_mul (log_le_self (by norm_num)) (screen_upper h.x_pos.le)
    (by positivity) (by norm_num)

lemma wheelLoss_small : wheelLoss =o[atTop] (fun x : ℝ => x) := by
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (8/ε)),
    Real.isLittleO_log_id_atTop.bound (show 0 < ε/4 by positivity)] with x hx hl hbig h₀
  have hl' : 0 < log x := by linarith
  have h1 : 8 ≤ ε * log x ^ 2 := by
    have hd := (div_le_iff₀ he).mp hbig
    nlinarith [mul_le_mul_of_nonneg_left (show log x ≤ log x ^ 2 by nlinarith) he.le]
  have h2 : x / log x ^ 2 ≤ ε*x/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h1 hx.le]
  rw [norm_eq_abs,abs_of_pos hl',id_eq,norm_eq_abs,abs_of_pos hx] at h₀
  rw [norm_eq_abs,wheelLoss,abs_of_nonneg (by positivity),norm_eq_abs,abs_of_pos hx]
  linarith

lemma wheel_subpower {δ β : ℝ} (hd : 0 < δ) (hb : 0 < β) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, δ * H X ≤ D → (D:ℝ) ≤ H X →
      (wheel (log X) D : ℝ) ≤ X^β := by
  filter_upwards [tendsto_log_atTop.eventually (size_data hd),
    tendsto_log_atTop.eventually (wheelLoss_small.bound hb),
    eventually_gt_atTop (1:ℝ)] with X hs he hx D hl hu
  have h := hs D hl hu
  have hp : 0 < wheel (log X) D := Nat.mul_pos h.pos (primorial_pos _)
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos (Real.log_pos hx)] at he
  have hx0 : 0 < X := by linarith
  rw [← log_le_log_iff (by positivity) (by positivity), Real.log_rpow hx0]
  exact h.wheel_bound.trans ((le_abs_self _).trans he)

/-- At the scale of the third prime, no translation or choice of class is
needed. This statement works on any interval of the given length. -/
def ThirdScreen : Prop :=
  ∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Q a : ℕ, primorial (screen (log X)) ∣ Q →
      (roughOffsets Q a (2*⌊c*H₀ X⌋₊+1)).card ≤ ⌊b * log X⌋₊

theorem third_screen (hs : ∀ u : ℕ, 256 ≤ u → CutoffBound u (17 * (u:ℝ) / log u)) :
    ThirdScreen := by
  intro b hb
  let c := b / 136
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  suffices atx : ∀ᶠ x : ℝ in atTop, ∀ Q a : ℕ, primorial (screen x) ∣ Q →
      (roughOffsets Q a (2*⌊c*(x*log x)⌋₊+1)).card ≤ ⌊b*x⌋₊ from
    tendsto_log_atTop.eventually atx
  filter_upwards [tendsto_screen.eventually (eventually_ge_atTop 256),
    eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 12),
    tendsto_log_atTop.eventually (eventually_ge_atTop (136/b)),
    (isLittleO_pow_log_id_atTop (n:=2)).bound (by norm_num : (0:ℝ)<1/2),
    tendsto_log_atTop.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/8))]
    with x hu hx hl hb' hh hll Q a hQ
  have hxu : 256 ≤ screen x := by exact_mod_cast hu
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < log x := by linarith
  have hbig : 136 ≤ log x * b := (div_le_iff₀ hb).mp hb'
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg (log x)),id_eq,norm_eq_abs,abs_of_pos hx0] at hh
  rw [id_eq,norm_eq_abs,norm_eq_abs,abs_of_pos hl0] at hll
  have hlog := screen_log hx0 hl (by linarith [le_abs_self (log (log x))]) (by linarith)
  have hu' := (screen_upper hx0.le).trans (div_le_self hx0.le (by nlinarith))
  have hfloor := Nat.floor_le (show 0 ≤ c*(x*log x) by positivity)
  apply Nat.le_floor
  refine (rough_interval a _ (by omega : 1 < screen x) hQ (hs _ hxu)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ b*x))
  unfold c at hfloor
  linarith only [mul_le_mul_of_nonneg_right hbig hx0.le,hu',hx,hfloor]

end
end Goldbach
