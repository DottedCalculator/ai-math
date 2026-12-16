import Goldbach.Shared.Box

/-! # Weighted Bessel bound for the second row -/
namespace Goldbach.Shared
open Real Finset Weights
noncomputable section

structure Spectrum (I : Finset ℚ) (P : SetP) : Prop where
  inside : ∀ r ∈ I, r ∈ Set.Ico (0:ℚ) 1
  away : ∀ r ∈ I, r ≠ 0
  period : ∀ r ∈ I, r.den ∣ Weights.period P

structure RowBound (P : SetP) (α ρ : Local) (C : ℝ) : Prop where
  primes : Primes P
  pos : ∀ p ∈ P, 0 < α p
  gain : ∀ p ∈ P, 0 < ρ p
  local_sum : ∀ p ∈ P, α p^2*p*ρ p + α p^2 + p*α p*ρ p ≤ 1
  total : (∑ p ∈ P, α p*ρ p) ≤ C

variable {P S T : SetP} {I : Finset ℚ} {α ρ : Local} {C : ℝ} {r : ℚ}

def entry (α ρ : Local) (r s : ℚ) :=
  ((r.den:ℝ)*factor α r) * (factor α s / s.den) * factor ρ (r-s)

namespace RowBound
variable (b : RowBound P α ρ C)
include b

lemma αnn : ∀ p ∈ P, 0 ≤ α p := fun p h => (b.pos p h).le
lemma ρnn : ∀ p ∈ P, 0 ≤ ρ p := fun p h => (b.gain p h).le

lemma fiber (hI : Spectrum I P) (hr : r.den ∣ period P) (hS : S ⊆ P) (hT : T ⊆ P)
    (V : Finset ℚ) (hv : ∀ s ∈ V, s ∈ I ∧ pieces s = S ∧ pieces (r-s) = T) :
    ∑ s ∈ V, entry α ρ r s ≤ box P (pieces r) S T α ρ := by
  by_cases h : V.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact box_nn b.αnn b.ρnn
  obtain ⟨s,hs⟩ := h
  have htriangle : Triangle (pieces r) S T := by
    rw [←(hv _ hs).2.1,←(hv _ hs).2.2]
    exact triangle _ _
  have hdn : ∀ s ∈ V, s ∈ Set.Ico (0:ℚ) 1 ∧ s.den = period S ∧ (r-s).den = period T := by
    intro v hm
    obtain ⟨hi,h₁,h₂⟩ := hv v hm
    rw [←h₁,←h₂,period_pieces b.primes (hI.period _ hi),
      period_pieces b.primes (diff_dvd hr (hI.period _ hi))]
    exact ⟨hI.inside _ hi,rfl,rfl⟩
  have hcard := Rational.fiber_card r (b.primes.sub hS).pos V hdn
  rw [gcd_period (b.primes.sub hS) (b.primes.sub hT)] at hcard
  let a := ((r.den:ℝ)*factor α r) * (mult α S / period S) * mult ρ T
  have ha : 0 ≤ a :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mult_nn b.αnn (pieces_sub b.primes hr))) (div_nonneg (mult_nn b.αnn hS) (by positivity)))
      (mult_nn b.ρnn hT)
  rw [box_eq b.primes (pieces_sub b.primes hr) hS hT htriangle,period_pieces b.primes hr]
  calc
    _ = ∑ _ ∈ V, a := by
      apply sum_congr rfl
      intro t ht
      unfold entry factor a
      rw [(hv _ ht).2.1,(hv _ ht).2.2,(hdn _ ht).2.1]
      rfl
    _ = a * V.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) ha

lemma entries (hI : Spectrum I P) (hr : r ∈ I) :
    ∑ s ∈ I, entry α ρ r s ≤ exp C := by
  have hd := hI.period _ hr
  have hm : ∀ s ∈ I, pieces s ∈ P.powerset :=
    fun s hs => mem_powerset.mpr (pieces_sub b.primes (hI.period s hs))
  rw [←sum_fiberwise_of_maps_to hm]
  apply le_trans (b:=∑ S ∈ P.powerset, ∑ T ∈ P.powerset, box P (pieces r) S T α ρ)
  · apply sum_le_sum
    intro S hS
    have hm' : ∀ s ∈ I.filter (fun s => pieces s = S), pieces (r-s) ∈ P.powerset :=
      fun s h => mem_powerset.mpr (pieces_sub b.primes
        (diff_dvd hd (hI.period _ (mem_filter.mp h).1)))
    rw [← sum_fiberwise_of_maps_to hm']
    apply sum_le_sum
    intro T hT
    apply b.fiber hI hd (mem_powerset.mp hS) (mem_powerset.mp hT)
    intro s hs
    obtain ⟨hs,h₂⟩ := mem_filter.mp hs
    exact ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2,h₂⟩
  rw [box_sum]
  have nn : ∀ p ∈ P, 0 ≤ α p * ρ p :=
    fun p h => mul_nonneg (b.αnn _ h) (b.ρnn _ h)
  apply le_trans _ ((prod_bound nn).trans (exp_le_exp.mpr b.total))
  apply prod_le_prod₀
  · intro p hp
    have := b.pos _ hp
    have := b.gain _ hp
    split <;> positivity
  intro p hp
  split
  · exact (b.local_sum _ hp).trans (le_add_of_nonneg_right (nn p hp))
  exact le_rfl

/-- The Schur weights are reciprocal denominators. -/
theorem energy {g ν : Mass} {L K : ℝ} {φ : ℚ → ℕ → ℂ} (hI : Spectrum I P)
    (ht : g.total = 1) (hdom : g.Dominated ν L) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hgram : ∀ r ∈ I, ∀ s ∈ I, ν.gram φ r s ≤
      factor α r * factor α s * (K * factor ρ (r-s))) :
    g.energy I φ ≤ L * (K * exp C) := by
  apply Mass.bessel ht hdom hL (by positivity) (fun r => 1/(r.den:ℝ))
    (fun r _ => by have := r.den_pos; positivity)
  intro r hr
  have hr0 : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b.entries hI hr) hK) (by positivity : 0 ≤ 1/(r.den:ℝ)))
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro s hs
  apply (mul_le_mul_of_nonneg_right (hgram r hr s hs) (by positivity : 0 ≤ 1/(s.den:ℝ))).trans_eq
  have hs0 : 0 < (s.den:ℝ) := by exact_mod_cast s.den_pos
  unfold entry
  field_simp

end RowBound
end
end Goldbach.Shared
