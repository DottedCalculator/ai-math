import Goldbach.Weights.Euler
import Goldbach.Rational
import Goldbach.Schur

/-!
# A product estimate for rational frequencies

For a fixed rational r, sort s by the two denominators of s and r-s.
The number of elements of each class is bounded by their gcd. At a
prime in the denominator of r one has three possible local cases.
At the other primes there are only two.
-/
namespace Goldbach.Shared
open Finset Weights
noncomputable section

abbrev SetP := Finset ℕ
abbrev Local := ℕ → ℝ

def pieces (s : ℚ) := s.den.primeFactors
def mult (f : Local) (S : SetP) : ℝ := ∏ p ∈ S, f p
def factor (f : Local) (r : ℚ) : ℝ := mult f (pieces r)

variable {P R S T : SetP} {r s : ℚ} {α ρ : Local}

lemma pieces_sub (hp : Primes P) (h : s.den ∣ period P) : pieces s ⊆ P := by
  intro p hm
  exact (hp.mem (Nat.prime_of_mem_primeFactors hm)).mpr ((Nat.dvd_of_mem_primeFactors hm).trans h)

lemma squarefree_period (hp : Primes P) : Squarefree (period P) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hm ih =>
    have h := hp.sub (subset_insert p P)
    have hpr := hp _ (mem_insert_self p P)
    rw [period_insert hm,Nat.squarefree_mul_iff]
    exact ⟨h.coprime hpr hm,hpr.squarefree,ih h⟩

lemma period_pieces (hp : Primes P) (h : s.den ∣ period P) : period (pieces s) = s.den :=
  Nat.prod_primeFactors_of_squarefree ((squarefree_period hp).squarefree_of_dvd h)

lemma gcd_period (hs : Primes S) (ht : Primes T) :
    Nat.gcd (period S) (period T) = period (S ∩ T) := by
  have he := Nat.prod_primeFactors_of_squarefree
    ((squarefree_period hs).squarefree_of_dvd (Nat.gcd_dvd_left _ (period T)))
  rw [Nat.primeFactors_gcd hs.pos.ne' ht.pos.ne',show (period S).primeFactors = S from
    Nat.primeFactors_prod hs,show (period T).primeFactors = T from Nat.primeFactors_prod ht] at he
  exact he.symm

lemma diff_dvd (hr : r.den ∣ period P) (hs : s.den ∣ period P) :
    (r-s).den ∣ period P :=
  (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd hr hs)

lemma sub_support (r s : ℚ) : pieces (r-s) ⊆ pieces r ∪ pieces s := by
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [mem_union]
  exact (hpr.dvd_mul.mp (hpd.trans (Rat.sub_den_dvd r s))).imp
    (fun h => Nat.mem_primeFactors.mpr ⟨hpr,h,r.den_nz⟩)
    (fun h => Nat.mem_primeFactors.mpr ⟨hpr,h,s.den_nz⟩)

structure Triangle (R S T : SetP) : Prop where
  r : R ⊆ S ∪ T
  s : S ⊆ R ∪ T
  t : T ⊆ R ∪ S

lemma triangle (r s : ℚ) : Triangle (pieces r) (pieces s) (pieces (r-s)) := by
  refine ⟨?_,by simpa using sub_support r (r-s),sub_support r s⟩
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hd : r.den ∣ s.den*(r-s).den := by
    simpa using (Rat.add_den_dvd_lcm s (r-s)).trans (Nat.lcm_dvd_mul _ _)
  exact mem_union.mpr ((hpr.dvd_mul.mp (hpd.trans hd)).imp
    (fun h => Nat.mem_primeFactors.mpr ⟨hpr,h,s.den_nz⟩)
    (fun h => Nat.mem_primeFactors.mpr ⟨hpr,h,(r-s).den_nz⟩))

lemma mult_nn (hf : ∀ p ∈ P, 0 ≤ α p) (hs : S ⊆ P) :
    0 ≤ mult α S := prod_nonneg fun _ h => hf _ (hs h)

lemma mult_pos (hf : ∀ p ∈ P, 0 < α p) (hs : S ⊆ P) :
    0 < mult α S := prod_pos fun _ h => hf _ (hs h)

lemma mult_period (S : SetP) : mult (fun p => p) S = (period S:ℝ) := by
  simp [mult,period]

lemma extend_prod (f : Local) (hs : S ⊆ P) :
    (∏ p ∈ P, if p ∈ S then f p else 1) = mult f S := by
  rw [prod_ite_mem,inter_eq_right.mpr hs]; rfl

lemma binary_sum (f : ℕ → Bool → ℝ) (P : SetP) :
    (∑ S ∈ P.powerset, ∏ p ∈ P, f p (decide (p ∈ S))) =
      ∏ p ∈ P, (f p true + f p false) := by
  rw [prod_add]
  apply sum_congr rfl
  intro S hS
  rw [← prod_sdiff (mem_powerset.mp hS),mul_comm]
  congr 1
  · apply prod_congr rfl
    intro p hp
    simp [hp]
  apply prod_congr rfl
  intro p hp
  simp [(mem_sdiff.mp hp).2]

def cell (α ρ : Local) (R : SetP) (p : ℕ) (i j : Bool) : ℝ :=
  if p ∈ R then
    if i then if j then α p^2 * p * ρ p else α p^2
    else if j then (p:ℝ) * α p * ρ p else 0
  else if i then if j then α p * ρ p else 0
    else if j then 0 else 1

def box (P R S T : SetP) (α ρ : Local) : ℝ :=
  ∏ p ∈ P, cell α ρ R p (decide (p ∈ S)) (decide (p ∈ T))

lemma box_nn (ha : ∀ p ∈ P, 0 ≤ α p) (hr : ∀ p ∈ P, 0 ≤ ρ p) :
    0 ≤ box P R S T α ρ := by
  apply prod_nonneg
  intro p h
  have := ha p h
  have := hr p h
  unfold cell
  split_ifs <;> positivity

lemma box_sum (P R : SetP) (α ρ : Local) :
    (∑ S ∈ P.powerset, ∑ T ∈ P.powerset, box P R S T α ρ) =
    ∏ p ∈ P, if p ∈ R then (α p^2*p*ρ p + α p^2 + p*α p*ρ p) else 1+α p*ρ p := by
  unfold box
  have h (S : SetP) := binary_sum (fun p => cell α ρ R p (decide (p ∈ S))) P
  simp only [h]
  rw [binary_sum (fun p i => cell α ρ R p i true + cell α ρ R p i false)]
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ R <;> simp [cell,hp,add_comm]

lemma box_eq (hp : Primes P) (hR : R ⊆ P) (hS : S ⊆ P) (hT : T ⊆ P)
    (h : Triangle R S T) (α ρ : Local) :
    box P R S T α ρ =
      ((period R:ℝ)*mult α R) * (mult α S / period S) * mult ρ T * period (S ∩ T) := by
  have hst := (inter_subset_left (s₁:=S) (s₂:=T)).trans hS
  rw [←mult_period,←mult_period,←mult_period,←extend_prod _ hR,←extend_prod α hR,
    ←extend_prod α hS,←extend_prod _ hS,←extend_prod _ hT,←extend_prod _ hst,
    ←prod_mul_distrib,←prod_div_distrib,←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hm
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hp _ hm).pos
  have h₁ : p ∈ R → p ∈ S ∨ p ∈ T := fun h' => mem_union.mp (h.r h')
  have h₂ : p ∈ S → p ∈ R ∨ p ∈ T := fun h' => mem_union.mp (h.s h')
  have h₃ : p ∈ T → p ∈ R ∨ p ∈ S := fun h' => mem_union.mp (h.t h')
  by_cases hr : p ∈ R <;> by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;>
    simp [cell,hr,hs,ht] at * <;> field_simp

end
end Goldbach.Shared
