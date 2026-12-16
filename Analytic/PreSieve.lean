import Goldbach.Parameters
import LongGapsBetweenPrimes
import OAI.NumberTheory.Jacobsthal.Estimates.SquarefreeHarmonic

/-!
# Preliminary congruences for the two windows (§2, sufficient version)

The centre may have any allowed class modulo D. We choose x/log²x in
place of u. The resulting bound has a larger absolute constant, which
is absorbed by choosing the window constant τ small enough.
-/
namespace Goldbach.Analytic
open Real Filter Finset LongGapsBetweenPrimes Translation
open OAI.Erdos970.NumberTheoryLean
noncomputable section

lemma cutoff_bound {z : ℕ} (hz : 256 ≤ z) :
    CutoffBound z (17 * (z:ℝ) / log z) := by
  intro f S hS ha
  have hsub : S ⊆ LargePrimeDeletion.cutoffSurvivors z z f := by
    intro i hi
    exact LargePrimeDeletion.mem_cutoffSurvivors.mpr ⟨mem_range.mp (hS hi),ha i hi⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (SquarefreeHarmonic.cutoffSurvivors_le_seventeen_of_le_cutoff z z f hz le_rfl)

lemma pi_upper : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, screen x ≤ n →
    (n.primeCounting:ℝ) ≤ 4*n / log n := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le zero_lt_one)
  filter_upwards [tendsto_screen.eventually (eventually_ge_atTop b)] with x hx n hn
  have h := hb n (hx.trans (Nat.cast_le.mpr hn))
  rw [Nat.floor_natCast] at h
  apply h.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (Nat.cast_nonneg _))
    (log_natCast_nonneg _)

variable {x : ℝ} {D : ℕ}

lemma z_parameters (h : SizeData x D) (hz : 4 * log (log x) ≤ coverLogZ x) :
    256 ≤ coverZ x ∧ (log x)^2 ≤ (coverZ x:ℝ) ∧ coverZ x ≤ screen x ∧
      coverZ x ≤ D ∧ coverLogZ x / 2 ≤ log (coverZ x) := by
  have hl := h.logs
  have h₀ := h.log_pos
  have hll := h.logs₂
  have hlow : log x ^ 4 ≤ exp (coverLogZ x) := by
    rw [← exp_log (by positivity : 0 < log x ^ 4),exp_le_exp,log_pow]
    simpa using hz
  have h4 : (12:ℝ)^4 ≤ log x^4 := by gcongr
  have hz256 : 256 ≤ coverZ x := Nat.le_floor (by push_cast; linarith)
  have hround : exp (coverLogZ x) < (coverZ x:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : log x ^ 2 ≤ (coverZ x : ℝ) := by
    have : log x ^ 2 ≤ log x ^ 4 / 2 := by
      have : 2 ≤ log x ^ 2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg (log x))]
    linarith
  have hZpos : 0 < (coverZ x : ℝ) := by linarith
  have hu : coverZ x ≤ screen x := by
    have hp : coverLogZ x ≤ log x / 2 := by
      rw [coverLogZ,div_le_iff₀ (by have := smoothScaleConstant_pos; positivity)]
      have hh : log (log (log x)) ≤ smoothScaleConstant * log (log x) / 2 := by
        nlinarith [log_le_self (by linarith : 0 ≤ log (log x)),smoothScaleConstant_gt_ten]
      linarith only [mul_le_mul_of_nonneg_left hh h₀.le]
    have he := (le_log_iff_exp_le (by exact_mod_cast h.screen_pos : (0:ℝ)<screen x)).mp
      (hp.trans h.log_screen)
    exact Nat.cast_le.mp ((Nat.floor_le (exp_pos _).le).trans he)
  refine ⟨hz256,hs,hu,hu.trans ?_,?_⟩
  · exact Nat.cast_le.mp ((screen_upper h.x_pos.le).trans
      ((div_le_self h.x_pos.le (by nlinarith)).trans h.low))
  · have he : exp (coverLogZ x) ≤ 2*(coverZ x:ℝ) := by linarith
    have hh := log_le_log (exp_pos _) he
    rw [log_exp,log_mul (by norm_num) hZpos.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- Cost of the restoration and small-prime steps. -/
def expense (k : ℕ) : ℝ := 6 * (cutoff k:ℝ) + 10880 * smoothScaleConstant

lemma expense_pos (k : ℕ) : 0 < expense k := by
  unfold expense
  have := smoothScaleConstant_pos
  positivity

lemma main_cost {τ : ℝ} (h : SizeData x D) (ht : 0 < τ)
    (htD : (D:ℝ) ≤ τ * span x) (hz : coverLogZ x / 2 ≤ log (coverZ x))
    (hc : 0 < coverLogZ x) :
    (320 * (D:ℝ) * log (log x) / log x) * (17 / log (coverZ x)) ≤
      10880 * smoothScaleConstant * τ * x := by
  have hl := h.log_pos
  have hl' : 0 < log (log x) := zero_lt_one.trans_le h.logs₂
  have hx := h.x_pos
  calc
    _ ≤ (320 * (τ * span x) * log (log x) / log x) * (17 / (coverLogZ x / 2)) := by
      have := le_of_lt (show 0 < log (coverZ x) by linarith)
      have hsp := (le_trans (Nat.cast_nonneg D) htD)
      gcongr
    _ = _ := by
      have hc' : log (log (log x)) ≠ 0 := by
        intro he
        simp [coverLogZ,he] at hc
      have := smoothScaleConstant_pos
      unfold span coverLogZ
      field_simp; ring

lemma expense_bound {k : ℕ} {τ : ℝ} (h : SizeData x D) (ht : 0 < τ)
    (htD : (D:ℝ) ≤ τ * span x)
    (hz : 4 * log (log x) ≤ coverLogZ x)
    (hπ : ∀ n : ℕ, screen x ≤ n → (n.primeCounting:ℝ) ≤ 4*n / log n)
    (hsm : ((smooth (6*D) (coverZ x)).card:ℝ) ≤ ((6*D:ℕ):ℝ)/log x^3) :
    6*(D:ℝ)*cutoff k + ((exceptional D (coverZ x) (screen x)).card:ℝ) *
      (17*(coverZ x:ℝ) / log (coverZ x)) ≤ expense k * τ * x * coverZ x := by
  obtain ⟨hz256,hs,_,_,hlog⟩ := z_parameters h hz
  have hp : 0 < coverZ x := by omega
  have hl := h.logs
  have hll := h.logs₂
  have hc : 0 < coverLogZ x := by linarith
  have hxp := h.x_pos
  have he := exceptional_bound h.pos h.screen_pos hp (by linarith : 2 ≤ log x)
    hll h.log_screen h.log_D hs h.quotient hπ hsm
  have hw := main_cost h ht htD hlog hc
  have hu := htD.trans (mul_le_mul_of_nonneg_left (span_upper hxp.le hll) ht.le)
  have h1 : (D:ℝ) ≤ τ * x * (coverZ x:ℝ) := by
    rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hxp.le) ht.le)
  have ht1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (cutoff k))
  have hlz : 0 < log (coverZ x) := by linarith
  have h2 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 17 / log (coverZ x))).trans hw) (Nat.cast_nonneg (α:=ℝ) (coverZ x))
  unfold expense
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith only [ht1,h2]


/-- Given any fixed positive allowance λ log X, a sufficiently small
positive constant in front of H makes the number of survivors fit.
The result is uniform in all permitted lists of at most cutoff k residues. -/
theorem preliminary (k : ℕ) {budget : ℝ} (hbudget : 0 < budget) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ x : ℝ in atTop, ∀ D : ℕ, δ * span x ≤ D → (D:ℝ) ≤ τ * span x →
        (∀ p : ℕ, p.Prime → p ≤ cutoff k → p ∣ D) →
        Cover D (wheel x D) ⌊budget*x⌋₊ k := by
  let τ := min 1 (budget / (2 * expense k))
  have he := expense_pos k
  have ht : 0 < τ := lt_min zero_lt_one (by positivity)
  have ht' : τ ≤ 1 := min_le_left ..
  have hτ : expense k * τ ≤ budget/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * expense k)).mp
      (min_le_right 1 (budget / (2 * expense k)))
    unfold τ; linarith
  refine ⟨τ,ht,ht',?_⟩
  intro δ hδ
  filter_upwards [size_data hδ, pi_upper, eventually_smooth_count, eventually_cover_parameters,
    eventually_ge_atTop (2/budget), eventually_gt_atTop (0:ℝ)]
    with x hsz hπ hsm hpar hbig hx D hl hu hsmall
  have hsp : 0 ≤ span x := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hu) ht
  have h := hsz D hl (hu.trans (mul_le_of_le_one_left hsp ht'))
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := hpar
  obtain ⟨hz256,_,hzu,hzD,_⟩ := z_parameters h hz
  have hpos : 0 < coverZ x := by omega
  have h6 : x ≤ (↑(6*D):ℝ) := by push_cast; linarith [h.low]
  have hcount : ((smooth (6*D) (coverZ x)).card:ℝ) ≤ ((6*D:ℕ):ℝ)/log x^3 := by
    classical
    exact hsm _ h6 _ (filter_subset ..) (fun _ hm => (mem_filter.mp hm).2)
  have hlog := log_natCast_nonneg (coverZ x)
  apply finite_cover h.pos hpos hzD hzu hsmall (by positivity) (cutoff_bound hz256)
  refine (expense_bound h ht hu hz hπ hcount).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have := (div_le_iff₀ hbudget).mp hbig
  linarith only [this, Nat.lt_floor_add_one (budget*x),mul_le_mul_of_nonneg_right hτ hx.le]

/-- The unconditional part of the full parameter-level construction. -/
theorem cover_frames (k : ℕ) (hk : 2 ≤ k) {budget : ℝ} (hbudget : 0 < budget) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ X : ℝ in atTop, ∀ (d D : ℕ) (S : Finset ℕ), Admissible X τ δ k d D S →
        Cover D (wheel (log X) D) ⌊budget * log X⌋₊ k := by
  obtain ⟨τ,ht,ht',hc⟩ := preliminary k hbudget
  refine ⟨τ,ht,ht',?_⟩
  intro δ hd
  filter_upwards [tendsto_log_atTop.eventually (hc δ hd)] with X h d D S hF
  have hcard : 2 ≤ S.card := by
    rw [hF.count]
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
  have hedge : (a,b) ∈ edges S := mem_edges.mpr ⟨ha,hb,hab⟩
  have hdD := (hF.toFrame.dvd_width hedge).trans (hF.divides _ hedge)
  exact h D (hF.lower.trans (Nat.cast_le.mpr (Nat.le_of_dvd hF.Dpos hdD))) hF.upper
    (fun p hp hl => (hF.contains p hp hl).trans hdD)

end
end Goldbach.Analytic
