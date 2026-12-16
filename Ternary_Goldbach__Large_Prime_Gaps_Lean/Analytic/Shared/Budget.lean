import Analytic.Shared.Inputs

/-! # A major-arc estimate uniform in the restricted first row -/
namespace Goldbach.Shared
open Finset Real Weights _root_.Goldbach.Fourier
noncomputable section

def scaleRight (k : ℕ) := (k:ℝ)^3 * (18 * exp 100)
def balance (k : ℕ) := 1024 * (1 + scaleRight k)
def tolerance (k : ℕ) := 1/(1024*balance k ^ 2)

lemma balance_ge (k : ℕ) : 1 ≤ balance k := by
  have : 0 ≤ scaleRight k := by unfold scaleRight; positivity
  unfold balance; linarith

lemma balance_pos (k : ℕ) : 0 < balance k := zero_lt_one.trans_le (balance_ge _)

lemma tolerance_pos (k : ℕ) : 0 < tolerance k := by
  have := balance_pos k
  unfold tolerance; positivity

/-- All conditions needed in addition to Setup. -/
structure Control (D : Design) (X Z : ℝ) : Prop where
  right : RowBound D.P (rightFactor D.B D.k) (decay D.B D.k) 100
  left : DiffBound D.P (leftFactor D.B D.k D.x) X (tolerance D.k)
  tiny : Z/X*Z^16 ≤ tolerance D.k

def scaled (u : ℝ) (f : ℚ → ℕ → ℂ) (r : ℚ) (x : ℕ) := (u:ℂ)*f r x

lemma energy_scaled (u : ℝ) (f : ℚ → ℕ → ℂ) (μ : Mass) (I : Finset ℚ) :
    μ.energy I (scaled u f) = u^2 * μ.energy I f := by
  unfold Mass.energy scaled
  simp_rw [Mass.amp_mul_left,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [mul_sum]

def packet (D : Design) (L : Line) (W : SievePoly) (Z : ℝ) (N : ℕ) : Packet where
  ι := ℚ
  I := active D Z
  left := scaled (balance D.k) (test (leftFactor D.B D.k D.x) L.Q)
  right := scaled (1/balance D.k) (test (rightFactor D.B D.k) L.Q)
  a r := Fourier.coeff L W r * e ((r:ℝ)/L.Q * ((L.A:ℝ)-N)) /
    ((Shared.factor (rightFactor D.B D.k) r:ℂ) * Shared.factor (leftFactor D.B D.k D.x) r)

variable {D : Design} {L : Line} {W : SievePoly} {X Z R V : ℝ} {N Q a : ℕ}
  {f g ν : Mass}

lemma spectrum (D : Design) (Z : ℝ) : Spectrum (active D Z) D.P :=
  ⟨fun _ h => (OAI.Problem337.MinorArc.mem_normalizedCenters.mp
      (mem_erase.mp (mem_filter.mp h).1).2).1,fun _ h => (mem_erase.mp (mem_filter.mp h).1).1,
    fun _ h => (mem_filter.mp h).2⟩

lemma active_den (r : ℚ) (h : r ∈ active D Z) : (r.den:ℝ) ≤ Z^16 :=
  den_le (mem_erase.mp (mem_filter.mp h).1).2

lemma factors_pos {r : ℚ} (D : Design) :
    0 < Shared.factor (rightFactor D.B D.k) r ∧
    0 < Shared.factor (leftFactor D.B D.k D.x) r :=
  ⟨prod_pos fun _ h => right_pos (Nat.prime_of_mem_primeFactors h) _ _,
    prod_pos fun _ h => left_pos (Nat.prime_of_mem_primeFactors h) _ _
      (zero_lt_one.trans_le D.env.pos)⟩

lemma packet_value (H : ThirdInput D X Z R V L W) (N x y : ℕ) :
    (packet D L W Z N).value x y = (principalError L W Z N).value x y := by
  apply congrArg Complex.re
  apply Eq.trans _ (sum_subset
    (show active D Z ⊆ nonzero Z from filter_subset _ _) ?_)
  · apply sum_congr rfl
    intro r _
    obtain ⟨h₁,h₂⟩ := factors_pos (r:=r) D
    have h₃ := factor_pos r
    have h₄ := balance_pos D.k
    have hu : (balance D.k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₄.ne'
    have ha : (Shared.factor (rightFactor D.B D.k) r:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr h₁.ne'
    have hb : (Shared.factor (leftFactor D.B D.k D.x) r:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr h₂.ne'
    have hc : (Fourier.factor r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₃.ne'
    simp only [packet,scaled,test,principalError,testWave,Complex.ofReal_div,Complex.ofReal_one]
    field_simp
  intro r hr h
  have hzero := H.vanish r hr (fun hd => h (mem_filter.mpr ⟨hr,hd⟩))
  simp [principalError,hzero]

lemma packet_cost (H : ThirdInput D X Z R V L W) :
    ∀ r ∈ (packet D L W Z N).I, ‖(packet D L W Z N).a r‖ ≤ 32 := by
  dsimp only [packet]
  intro r hr
  obtain ⟨h₁,h₂⟩ := factors_pos (r:=r) D
  rw [norm_div,norm_mul,norm_e,mul_one,norm_mul,Complex.norm_of_nonneg h₁.le,
    Complex.norm_of_nonneg h₂.le,div_le_iff₀ (mul_pos h₁ h₂)]
  exact H.coeff _ hr

lemma left_energy (h : Control D X Z) (hq : 0 < Q) (hres : f.On fun x => x ≡ a [MOD Q])
    (hf : f.total = 1) (hs : f.On fun x => (x:ℝ) ≤ X) (hc : f.Cap (Z/X)) :
    f.energy (active D Z)
      (scaled (balance D.k) (test (leftFactor D.B D.k D.x) Q)) ≤ 1/512 := by
  rw [energy_scaled]
  have hI := spectrum D Z
  have he := h.left.energy hI (show 0 ≤ Z^16 by positivity) active_den hf hs hc
    (fun _ hm => grid_bound hq hres D.env.primes hI _ hm)
  apply le_trans (mul_le_mul_of_nonneg_left (he.trans (add_le_add le_rfl h.tiny))
    (sq_nonneg (balance D.k)))
  have := balance_pos D.k
  unfold tolerance
  field_simp
  norm_num

lemma right_energy (h : Control D X Z) (hν : regularRow D Z Q ν) (hg : TestMass g ν D.k) :
    g.energy (active D Z)
      (scaled (1 / balance D.k) (test (rightFactor D.B D.k) Q)) ≤ 1/512 := by
  have hI := spectrum D Z
  let α := rightFactor D.B D.k
  have he : g.energy (active D Z) (test α Q) ≤ scaleRight D.k := by
    apply h.right.energy hI hg.prob hg.dom (by positivity) (by norm_num : (0:ℝ) ≤ 18)
    intro r hr s hs
    have hden : ((r-s).den:ℝ) ≤ Z^32 := by
      apply (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos r.den_pos s.den_pos)
        (Rat.sub_den_dvd r s))).trans
      rw [Nat.cast_mul]
      exact (mul_le_mul (active_den r hr) (active_den s hs) (by positivity)
        (by positivity)).trans_eq (by ring)
    have ha := (factors_pos (r:=r) D).1
    have hb := (factors_pos (r:=s) D).1
    rw [gram_test _ _ _ _ _ ha.le hb.le]
    exact mul_le_mul_of_nonneg_left
      (hν _ hden (diff_dvd (hI.period _ hr) (hI.period _ hs))) (mul_nonneg ha.le hb.le)
  rw [energy_scaled]
  apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hb := balance_pos D.k
  have ht : 512*scaleRight D.k ≤ balance D.k := by
    have : 0 ≤ scaleRight D.k := by unfold scaleRight; positivity
    unfold balance; linarith
  field_simp
  nlinarith [balance_ge D.k]

theorem packet_budget (h : Control D X Z) (H : ThirdInput D X Z R V L W)
    (hf : f.total = 1) (hs : f.On fun x => (x:ℝ) ≤ X)
    (hres : f.On fun x => x ≡ a [MOD L.Q]) (hc : f.Cap (Z/X))
    (hν : regularRow D Z L.Q ν) (hg : TestMass g ν D.k) :
    (packet D L W Z N).Budget f g (1/8) :=
  Packet.budget_of_bounds _ (by norm_num : (0:ℝ) ≤ 32) (packet_cost H)
    (left_energy h L.pos hres hf hs hc) (right_energy h hν hg) (by norm_num)

end
end Goldbach.Shared
