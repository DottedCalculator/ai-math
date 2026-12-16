import Goldbach.Weights.Design

/-!
# Dyadic construction of the one-coordinate profiles

The paper uses integral expressions for its divisor coefficients.
A step function works here. At scale 2^j T, give every squarefree divisor
of logarithmic size ≤ 2^j T an additional coefficient 2^(-j). The gain is
linear in the number of scales, while the mass is bounded independently of
that number. No smooth approximation or passage to a simplex integral is
needed.
-/

namespace Goldbach.Weights
open Finset Real
noncomputable section

def layer (T : ℝ) (j : ℕ) (s : Finset ℕ) : ℝ :=
  if cost s ≤ 2^j*T then (1/2:ℝ)^j else 0

def ladder (T : ℝ) (J : ℕ) (s : Finset ℕ) := ∑ j ∈ range J, layer T j s

def levelSet (P : Finset ℕ) (t : ℝ) := P.powerset.filter (fun s => cost s ≤ t)
def harmonicMass (P : Finset ℕ) (t : ℝ) := ∑ s ∈ levelSet P t, voltage s
def harmonicPrice (P : Finset ℕ) (b t : ℝ) := ∑ s ∈ levelSet P t, voltage s * price b s

/-- Only constant-factor estimates are used, not asymptotic equivalents. -/
structure LayerBounds (P : Finset ℕ) (b L c C T : ℝ) (J : ℕ) : Prop where
  primes : Primes P
  free : 0 ≤ b
  logpos : 0 < L
  low : 0 < c
  high : 0 < C
  start : 0 < T
  steps : 0 < J
  lower : ∀ j < J, c * (2^j*T) / L ≤ harmonicMass P (2^j*T)
  upper : ∀ j < J, harmonicMass P (2^j*T) ≤ C * (2^j*T) / L
  prices : ∀ j < J, harmonicPrice P b (2^j*T) ≤ C * (2^j*T)^2/L

variable {P s t : Finset ℕ} {b L c C T : ℝ} {J j : ℕ}

lemma cost_mono (h : s ⊆ t) : cost s ≤ cost t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => log_natCast_nonneg _

lemma layer_nn (T : ℝ) (j : ℕ) (s : Finset ℕ) : 0 ≤ layer T j s := by
  rw [layer]; split <;> positivity

lemma ladder_nn (T : ℝ) (J : ℕ) (s : Finset ℕ) : 0 ≤ ladder T J s :=
  sum_nonneg fun i _ => layer_nn T i s

lemma ladder_mono (h : s ⊆ t) (T : ℝ) (J : ℕ) : ladder T J t ≤ ladder T J s := by
  apply sum_le_sum
  intro i _
  unfold layer
  split
  · next ht => rw [ite_eq_left ((cost_mono h).trans ht)]
  exact layer_nn T i s

lemma geom_half (J : ℕ) : ∑ j ∈ range J, (1/2:ℝ)^j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]
  linarith [show 0 ≤ (1/2:ℝ)^J by positivity]

lemma ladder_le (T : ℝ) (J : ℕ) (s : Finset ℕ) : ladder T J s ≤ 2 := by
  apply le_trans _ (geom_half J)
  apply sum_le_sum
  intro j _
  unfold layer
  split <;> simp

lemma ladder_ge (hj : 0 < J) (ht : cost s ≤ T) : 1 ≤ ladder T J s := by
  apply le_trans _ (single_le_sum (s:=range J) (f:=fun i => layer T i s)
    (fun i _ => layer_nn T i s) (mem_range.mpr hj))
  simp [layer,ht]

lemma ladder_support (ht : 0 < T) (h : ladder T J s ≠ 0) : cost s ≤ 2^J*T := by
  by_contra hn
  apply h
  apply sum_eq_zero
  intro j hj
  exact ite_eq_right fun h' => hn (h'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le) ht.le))

lemma ladder_sq (T : ℝ) (J : ℕ) (s : Finset ℕ) :
    ladder T J s ^ 2 ≤ 4 * ∑ j ∈ range J, (layer T j s)^2 := by
  let U := (range J).filter fun j => cost s ≤ 2^j*T
  have he : ladder T J s = ∑ j ∈ U, (1/2:ℝ)^j := by rw [ladder]; exact (sum_filter ..).symm
  rcases U.eq_empty_or_nonempty with hz|hu
  · rw [he,hz,sum_empty]; norm_num; positivity
  let i := U.min' hu
  have hi : i ∈ U := U.min'_mem hu
  obtain ⟨hi',h₁⟩ := mem_filter.mp hi
  have hlt := mem_range.mp hi'
  have hb : U ⊆ Ico i J := fun j hj =>
    mem_Ico.mpr ⟨U.min'_le _ hj,mem_range.mp (mem_filter.mp hj).1⟩
  have hh : ladder T J s ≤ 2*(1/2:ℝ)^i := by
    rw [he]
    apply (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => by positivity)).trans
    rw [geom_sum_Ico (by norm_num : (1/2:ℝ) ≠ 1) hlt.le]
    rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]
    linarith [show (0:ℝ) ≤ (1/2:ℝ)^J by positivity]
  apply (pow_le_pow_left₀ (ladder_nn T J s) hh 2).trans
  rw [mul_pow,show (2:ℝ)^2=4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_trans (by rw [layer,ite_eq_left h₁] : ((1/2:ℝ)^i)^2 ≤ (layer T i s)^2)
    (single_le_sum (fun j _ => sq_nonneg (layer T j s)) hi')

lemma layer_gain (P : Finset ℕ) (T : ℝ) (j : ℕ) :
    gain P (layer T j) = (1/2:ℝ)^j * harmonicMass P (2^j*T) := by
  simp only [gain,layer,harmonicMass,levelSet,sum_filter,ite_mul,zero_mul,mul_sum,mul_ite,mul_zero]

lemma layer_mass (P : Finset ℕ) (T : ℝ) (j : ℕ) :
    mass P (layer T j) = ((1/2:ℝ)^j)^2 * harmonicMass P (2^j*T) := by
  simp only [mass,layer,harmonicMass,levelSet,sum_filter,ite_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,ite_mul,zero_mul,mul_sum,mul_ite,mul_zero]

lemma layer_budget (P : Finset ℕ) (T b : ℝ) (j : ℕ) :
    budget P (layer T j) (price b) = ((1/2:ℝ)^j)^2 * harmonicPrice P b (2^j*T) := by
  simp only [budget,layer,harmonicPrice,levelSet,sum_filter,ite_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,ite_mul,zero_mul,mul_sum,mul_ite,mul_zero,mul_assoc]

namespace LayerBounds
variable (H : LayerBounds P b L c C T J)
include H

lemma ladder_gain : (J:ℝ) * (c*T/L) ≤ gain P (ladder T J) := by
  have ht := H.start
  have hl := H.logpos
  have he : (J:ℝ) * (c*T/L) = ∑ _j ∈ range J, c*T/L := by simp
  rw [he,gain]
  simp only [ladder,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  change _ ≤ gain P (layer T i)
  rw [layer_gain]
  apply le_trans _ (mul_le_mul_of_nonneg_left (H.lower i (mem_range.mp hi))
    (by positivity : 0 ≤ (1/2:ℝ)^i))
  rw [div_pow,one_pow]
  field_simp
  exact le_rfl

lemma ladder_mass : mass P (ladder T J) ≤ 8 * (C*T/L) := by
  have hl := H.logpos
  have ht := H.start
  have hc := H.high
  calc
    _ ≤ ∑ s ∈ P.powerset, (4 * ∑ j ∈ range J, (layer T j s)^2) * voltage s := by
      apply sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_right (ladder_sq ..) (voltage_pos (H.primes.sub (mem_powerset.mp hs))).le
    _ = 4 * ∑ j ∈ range J, mass P (layer T j) := by
      simp only [mass,mul_assoc,sum_mul,←mul_sum]
      rw [sum_comm]
    _ ≤ 4 * ∑ i ∈ range J, (1/2:ℝ)^i * (C*T/L) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i hi
      rw [layer_mass]
      apply (mul_le_mul_of_nonneg_left (H.upper _ (mem_range.mp hi)) (sq_nonneg _)).trans_eq
      rw [div_pow,one_pow]
      field_simp
    _ ≤ _ := by
      rw [←sum_mul]
      linarith only [mul_le_mul_of_nonneg_right (geom_half J) (by positivity : 0 ≤ C*T/L)]

lemma ladder_mass_lower : c*T/L ≤ mass P (ladder T J) := by
  have h := H.lower 0 H.steps
  rw [pow_zero,one_mul] at h
  apply h.trans
  rw [harmonicMass,levelSet,sum_filter,mass]
  apply sum_le_sum
  intro s hs
  have hn := (voltage_pos (H.primes.sub (mem_powerset.mp hs))).le
  split
  · next h' => exact le_mul_of_one_le_left hn (one_le_pow₀ (ladder_ge H.steps h'))
  exact mul_nonneg (sq_nonneg _) hn

lemma ladder_budget : budget P (ladder T J) (price b) ≤ 4*J * (C*T^2/L) := by
  have hl := H.logpos
  have ht := H.start
  calc
    _ ≤ ∑ s ∈ P.powerset, (4 * ∑ j ∈ range J, (layer T j s)^2) * voltage s * price b s := by
      apply sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ladder_sq ..) (voltage_pos (H.primes.sub (mem_powerset.mp hs))).le)
        (price_nn H.free s)
    _ = 4 * ∑ j ∈ range J, budget P (layer T j) (price b) := by
      simp only [budget,mul_assoc,sum_mul,←mul_sum]
      rw [sum_comm]
    _ ≤ 4 * ∑ _i ∈ range J, C*T^2/L := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i hi
      rw [layer_budget]
      apply (mul_le_mul_of_nonneg_left (H.prices _ (mem_range.mp hi)) (sq_nonneg _)).trans_eq
      rw [div_pow,one_pow]
      field_simp
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,mul_assoc]

end LayerBounds
end
end Goldbach.Weights
