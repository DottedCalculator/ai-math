import Analytic.Progression.Estimate

/-! # The covering budget under (1.7) -/
namespace Goldbach.Progression
open Real Filter Finset Weights Triple Sharp LongGapsBetweenPrimes Translation
noncomputable section
open Classical
variable {x A ν τ α : ℝ} {N D p k : ℕ}

def expense (A : ℝ) (p k : ℕ) :=
  3*Sharp.expense p k + 2*loss A p*(10880*smoothScaleConstant)

lemma expense_pos (hA : 1 ≤ A) (p k : ℕ) : 0 < expense A p k := by
  have := smoothScaleConstant_pos
  have := Sharp.expense_pos p k
  have := loss_pos hA p
  unfold expense; positivity

lemma cost_bound (hA : 1 ≤ A) (hp : ν+2 ≤ p) (hx : x = log N) (c : Cutoff p x)
    (hl : 400 ≤ log x) (h : SizeData x D) (hs : TiltBound x)
    (hz : 4*log (log x) ≤ coverLogZ x) (hN : Condition A ν N) (ht : 0 < τ)
    (hD : (D:ℝ) ≤ τ*span x)
    (hπ : ∀ n : ℕ, cut p x ≤ n → (n.primeCounting:ℝ) ≤ 4*n / log n)
    (hsm : ((Translation.smooth (6*D) (coverZ x)).card:ℝ) ≤ ((6*D:ℕ):ℝ)/log x^3) :
    cost N D (coverZ x) (cut p x) (cutoff k) (17*(coverZ x:ℝ) / log (coverZ x)) ≤
      expense A p k * τ * x * coverZ x := by
  have he := Sharp.expense_bound (k:=k) h c ht hD hz hπ hsm
  have h₁ := leftover_bound hA hp hx c hl h hs hz hN
  have hll := h.logs₂
  have h₀ := h.log_pos
  have he' : 0 < coverLogZ x := by linarith
  obtain ⟨_,_,_,_,hlog⟩ := Analytic.z_parameters h hz
  have hw := Analytic.main_cost h ht hD hlog he'
  have hlg : 0 < log (coverZ x) := by linarith
  have hpos := loss_pos hA p
  have hsmall : 0 ≤ D*log (log x)/log x := by
    have : 0 < log (log x) := by linarith
    positivity
  have h₂ : ((leftover N D (coverZ x) (cut p x)).card:ℝ) ≤
      loss A p * (320*D*log (log x)/log x) := by
    apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ hpos.le
    rw [mul_assoc (320:ℝ),mul_div_assoc (320:ℝ)]
    exact le_mul_of_one_le_left hsmall (by norm_num)
  have h₃ : ((leftover N D (coverZ x) (cut p x)).card:ℝ) *
      (2*(17*(coverZ x:ℝ) / log (coverZ x))) ≤
      (2*loss A p*(10880*smoothScaleConstant*τ*x)) * coverZ x := by
    apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 2*(17*(coverZ x:ℝ) /
      log (coverZ x)))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ 2*loss A p)) (Nat.cast_nonneg (coverZ x)))
    exact le_of_eq (by ring)
  have hnn : 0 ≤ ((exceptional D (coverZ x) (cut p x)).card:ℝ) *
      (17*(coverZ x:ℝ)/log (coverZ x)) := by positivity
  unfold cost allowance reverseCost expense
  linarith only [he,h₃,hnn]

theorem full_cover (hA : 1 ≤ A) (hp : ν+2 ≤ p) (hp' : 2 ≤ p) (K : ℕ) (hα : 0 < α) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, Condition A ν N →
      ∀ d : ℕ, τ*H N/4 ≤ d → (d:ℝ) ≤ τ*H N →
      ∀ a : ℕ, Signs N d a → ∀ S : Finset ℕ, S.card ≤ K →
      Plan N d (Sharp.wheel p (log N) d) a S →
        Classes N d (Sharp.wheel p (log N) d) ⌊α*log N⌋₊ S := by
  let κ := 3*K
  let τ := min (1/2) (α/(4*expense A p κ))
  have he := expense_pos hA p κ
  have ht : 0 < τ := lt_min (by norm_num) (by positivity)
  have ht' : τ ≤ 1/2 := min_le_left ..
  have hτ : expense A p κ * (2*τ) ≤ α/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*expense A p κ)).mp
      (min_le_right (1/2) (α/(4*expense A p κ)))
    unfold τ; linarith
  have htop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨τ,ht,by linarith,?_⟩
  filter_upwards [htop.eventually (size_data (show 0 < τ/4 by positivity)),
    htop.eventually (prime_bound p),htop.eventually (eventual_cutoff hp'),
    htop.eventually eventually_smooth_count,htop.eventually eventually_cover_parameters,
    htop.eventually (eventually_ge_atTop (2/α)),
    htop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 400)),
    htop.eventually eventual_tilt] with N hsz hπ hc hsm hz' hbig hl htilt hN d hd hu a ha S hS P
  let x := log N
  change τ*span x/4 ≤ d at hd
  change (d:ℝ) ≤ τ*span x at hu
  have hx : 0 < x := hc.pos
  have hsp : 0 ≤ span x := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hu) ht
  have hd' := hsz d (by linarith) (hu.trans (mul_le_of_le_one_left hsp (by linarith)))
  let D := 2*d
  have hD : (D:ℝ) ≤ (2*τ)*span x := by unfold D; push_cast; linarith
  have h := hsz D (by unfold D; push_cast; linarith)
    (hD.trans (mul_le_of_le_one_left hsp (by linarith)))
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := hz'
  obtain ⟨hz256,_,_,hzd,_⟩ := Analytic.z_parameters hd' hz
  have hzu := cutoff_aux hc h.logs₂
  have h6 : x ≤ (↑(6*D:ℕ):ℝ) := by push_cast; linarith [h.low]
  have hcount : ((Translation.smooth (6*D) (coverZ x)).card:ℝ) ≤ ((6*D:ℕ):ℝ)/log x^3 :=
    hsm _ h6 _ (filter_subset ..) (fun _ hm => (mem_filter.mp hm).2)
  have hlog := log_natCast_nonneg (coverZ x)
  have hq : 0 < Sharp.wheel p x d := Nat.mul_pos hd'.pos (primorial_pos _)
  have hs' : 3*S.card ≤ cutoff κ := by unfold cutoff κ; omega
  apply coordinated ((by decide : 2 ≤ 256).trans hz256) hzd hzu hq (dvd_mul_right ..)
    (fun _ h h' => dvd_mul_of_dvd_right (h.dvd_primorial_iff.mpr h') _) P ha
    (by positivity) (Analytic.cutoff_bound hz256) hs'
  apply (cost_bound hA hp rfl hc hl h htilt hz hN (by positivity : 0 < 2*τ) hD hπ hcount).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have := (div_le_iff₀ hα).mp hbig
  linarith only [this,Nat.lt_floor_add_one (α*x),mul_le_mul_of_nonneg_right hτ hx.le]

end
end Goldbach.Progression
