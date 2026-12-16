import Goldbach.Sharp.Scales
import Analytic.Triple.FullScale

/-! # Effect of the smaller cutoff on the simultaneous covering argument -/
namespace Goldbach.Sharp
open Finset Filter Real LongGapsBetweenPrimes Translation
noncomputable section
variable {p D : ℕ} {x : ℝ}

lemma prime_bound (p : ℕ) : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, cut p x ≤ n →
    (n.primeCounting:ℝ) ≤ 4*n / log n := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le zero_lt_one)
  filter_upwards [(cut_top p).eventually (eventually_ge_atTop b)] with x hx n hn
  have h := hb n (hx.trans (Nat.cast_le.mpr hn))
  rw [Nat.floor_natCast] at h
  apply h.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (Nat.cast_nonneg _))
    (log_natCast_nonneg _)

lemma cutoff_aux (h : Cutoff p x) (hl : 1 ≤ log (log x)) : coverZ x ≤ cut p x := by
  have h₀ := h.logs_pos
  have hp : coverLogZ x ≤ log x/2 := by
    rw [coverLogZ,div_le_iff₀ (by have := smoothScaleConstant_pos; positivity)]
    have hh : log (log (log x)) ≤ smoothScaleConstant * log (log x) / 2 := by
      nlinarith [log_le_self (by linarith : 0 ≤ log (log x)),smoothScaleConstant_gt_ten]
    linarith only [mul_le_mul_of_nonneg_left hh h₀.le]
  have he := (le_log_iff_exp_le (by exact_mod_cast h.nonzero : (0:ℝ) < cut p x)).mp
    (hp.trans h.height)
  exact Nat.cast_le.mp ((Nat.floor_le (exp_pos _).le).trans he)

lemma exceptional_size (h : SizeData x D) (c : Cutoff p x) {z : ℕ} (hz : 0 < z)
    (hs : log x^2 ≤ (z:ℝ))
    (hπ : ∀ n : ℕ, cut p x ≤ n → (n.primeCounting:ℝ) ≤ 4*n / log n)
    (hsm : ((smooth (6*D) z).card:ℝ) ≤ ((6*D:ℕ):ℝ)/log x^3) :
    ((exceptional D z (cut p x)).card:ℝ) ≤
      (p+3:ℝ) * (320*D*log (log x)/log x) := by
  have hL0 := c.logs_pos
  have hd := h.pos
  have hDlog := h.log_D
  have hL := h.logs
  have hLL := h.logs₂
  have hquot := c.quotient h.high
  have hc := (card_le_card (classify (z:=z) hd c.nonzero)).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_add,Nat.cast_add]
  apply (add_le_add (add_le_add hsm (pinned_bound _ hd hz))
    (large_bound hL0 c.nonzero c.height hπ)).trans
  push_cast
  let L := log x
  have h₁ : 6 * (D:ℝ) / L^3 ≤ 6 * D / L :=
    div_le_div_of_nonneg_left (by positivity) hL0 (by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ L by unfold L; linarith) (show 1 ≤ (3:ℕ) by decide))
  have h₂ : 2*log D * (6*D/(z:ℝ)) ≤ 24*D/L := by
    calc
      _ ≤ 2*(2*L)*(6*D/L^2) := by
        have hL' : 0 < L := hL0
        gcongr
      _ = _ := by unfold L; field_simp; ring
  have h₃ : 8*(6*D:ℝ)/L * (1 + log (↑(6*D / cut p x):ℝ)) ≤
      8*(6*D:ℝ)/L * ((p+4:ℝ)*log L) := by
    apply mul_le_mul_of_nonneg_left _ (by unfold L; positivity)
    unfold L; linarith
  have h₄ := mul_le_mul_of_nonneg_left hLL (show 0 ≤ (D:ℝ)/log x by positivity)
  have h₅ : 0 ≤ (D:ℝ)/log x := by positivity
  have h₆ : 0 ≤ (p:ℝ)*(D:ℝ)*log (log x)/log x := by
    have : 0 < log (log x) := by linarith
    positivity
  unfold L at *
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

def expense (p k : ℕ) := 6*(cutoff k:ℝ) + (p+3:ℝ) * (10880 * smoothScaleConstant)

lemma expense_pos (p k : ℕ) : 0 < expense p k := by
  have := smoothScaleConstant_pos
  unfold expense; positivity

lemma expense_bound {k : ℕ} {τ : ℝ} (h : SizeData x D) (c : Cutoff p x) (ht : 0 < τ)
    (htD : (D:ℝ) ≤ τ * span x) (hz : 4 * log (log x) ≤ coverLogZ x)
    (hπ : ∀ n : ℕ, cut p x ≤ n → (n.primeCounting:ℝ) ≤ 4*n / log n)
    (hsm : ((smooth (6*D) (coverZ x)).card:ℝ) ≤ ((6*D:ℕ):ℝ)/log x^3) :
    6*(D:ℝ)*cutoff k + ((exceptional D (coverZ x) (cut p x)).card:ℝ) *
      (17*(coverZ x:ℝ) / log (coverZ x)) ≤ expense p k * τ * x * coverZ x := by
  obtain ⟨hz256,hs,_,_,hlog⟩ := Analytic.z_parameters h hz
  have hp : 0 < coverZ x := by omega
  have hl := h.logs
  have hll := h.logs₂
  have hc : 0 < coverLogZ x := by linarith
  have hxp := h.x_pos
  have he := exceptional_size h c hp hs hπ hsm
  have hw := Analytic.main_cost h ht htD hlog hc
  have hu := htD.trans (mul_le_mul_of_nonneg_left (span_upper hxp.le hll) ht.le)
  have h1 : (D:ℝ) ≤ τ * x * (coverZ x:ℝ) := by
    rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hxp.le) ht.le)
  have ht1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (cutoff k))
  have hlz : 0 < log (coverZ x) := by linarith
  have h2 := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 17 / log (coverZ x))
  rw [mul_assoc (p+3:ℝ)] at h2
  have h3 := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (p+3:ℝ) by positivity))) (Nat.cast_nonneg (α:=ℝ) (coverZ x))
  unfold expense
  simp only [div_eq_mul_inv] at h3 ⊢
  linarith only [ht1,h3]

theorem cover_budget (hpow : 2 ≤ p) (k : ℕ) {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ a ∧ ∀ᶠ x : ℝ in atTop,
      ∀ A : ℕ, τ*span x/4 ≤ A → (A:ℝ) ≤ τ*span x →
        SizeData x A ∧ 4 * log (log x) ≤ coverLogZ x ∧ coverZ x ≤ cut p x ∧
        4 * Triple.allowance (2*A) (coverZ x) (cut p x) (cutoff (3*k))
          (17*(coverZ x:ℝ) / log (coverZ x)) ≤ (↑⌊b*x⌋₊:ℝ)*coverZ x := by
  let κ := 3*k
  let τ := min (min (1/2) a) (b/(16 * expense p κ))
  have he := expense_pos p κ
  have ht : 0 < τ := lt_min (lt_min (by norm_num) ha) (by positivity)
  have ht' : τ ≤ 1/2 := (min_le_left ..).trans (min_le_left ..)
  have hτ : 4*(expense p κ * (2*τ)) ≤ b/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16 * expense p κ)).mp
      (min_le_right (min (1/2) a) (b / (16 * expense p κ)))
    unfold τ; linarith
  refine ⟨τ,ht,by linarith,(min_le_left ..).trans (min_le_right ..),?_⟩
  filter_upwards [size_data (show 0 < τ/4 by positivity),prime_bound p,eventual_cutoff hpow,
    eventually_smooth_count,eventually_cover_parameters,
    eventually_ge_atTop (2/b),eventually_gt_atTop (0:ℝ)]
    with x hsz hπ hcut hsm hpar hbig hx A hl hu
  have hsp : 0 ≤ span x := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hu) ht
  have hA := hsz A (by linarith) (hu.trans (mul_le_of_le_one_left hsp (by linarith)))
  let D := 2*A
  have hD : (D:ℝ) ≤ (2*τ)*span x := by unfold D; push_cast; linarith
  have h := hsz D (by unfold D; push_cast; linarith)
    (hD.trans (mul_le_of_le_one_left hsp (by linarith)))
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := hpar
  have hzu := cutoff_aux hcut h.logs₂
  have h6 : x ≤ (↑(6*D:ℕ):ℝ) := by push_cast; linarith [h.low]
  have hcount : ((Translation.smooth (6*D) (coverZ x)).card:ℝ) ≤ ((6*D:ℕ):ℝ)/log x^3 := by
    classical
    exact hsm _ h6 _ (filter_subset ..) (fun _ hm => (mem_filter.mp hm).2)
  refine ⟨hA,hz,hzu,?_⟩
  have hb' := expense_bound (k:=κ) h hcut (by positivity : 0 < 2*τ) hD hz hπ hcount
  unfold Triple.allowance
  apply (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have := (div_le_iff₀ hb).mp hbig
  linarith only [this,Nat.lt_floor_add_one (b*x),mul_le_mul_of_nonneg_right hτ hx.le]

theorem full_cover (hpow : 2 ≤ p) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ᶠ x : ℝ in atTop,
      ∀ A : ℕ, τ*span x/4 ≤ A → (A:ℝ) ≤ τ*span x →
      ∀ N a : ℕ, (∀ r : ℕ, r.Prime → r ∣ Sharp.wheel p x A → N ≡ 3 [MOD r]) →
      Signs N A a → ∀ S : Finset ℕ, S.card ≤ k →
      Triple.Plan N A (Sharp.wheel p x A) a S → Triple.Classes N A (Sharp.wheel p x A) ⌊b*x⌋₊ S := by
  obtain ⟨τ,ht,hτ,_,h⟩ := cover_budget hpow k hb zero_lt_one
  refine ⟨τ,ht,hτ,?_⟩
  filter_upwards [h] with x h' A hl hu N a hN ha S hs P
  obtain ⟨hA,hz,hzu,hc⟩ := h' A hl hu
  obtain ⟨hz256,_,_,hzA,_⟩ := Analytic.z_parameters hA hz
  let κ := 3*k
  have hlog := log_natCast_nonneg (coverZ x)
  have hq : 0 < Sharp.wheel p x A := Nat.mul_pos hA.pos (primorial_pos _)
  have hs' : 3*S.card ≤ cutoff κ := by unfold cutoff κ; omega
  exact Triple.coordinated (by omega : 2 ≤ coverZ x) hzA hzu hq (dvd_mul_right ..)
    (fun _ hp h => dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr h) _)
    hN P ha (by positivity) (Analytic.cutoff_bound hz256) hs' hc

end
end Goldbach.Sharp
