import Goldbach.Shared.Right

/-! # A uniform bound for the first row using differences

Enlarging the numerators with a given denominator to the whole Fourier
grid gives a collision probability modulo that denominator. For distinct
starts, the contributing denominators all divide a single positive integer
≤ X. For equal starts we use the cap on a single atom of the measure.
-/
namespace Goldbach.Shared
open Finset Weights
noncomputable section

def penalty (β : Local) (p : ℕ) := (p:ℝ) * β p ^ 2
def cost (β : Local) (S : SetP) := mult (penalty β) S
def terms (I : Finset ℚ) := I.image pieces

def collision (β : Local) (S : SetP) (x y : ℕ) :=
  if x ≡ y [MOD period S] then cost β S else 0

structure DiffBound (P : SetP) (β : Local) (X ε : ℝ) : Prop where
  primes : Primes P
  pos : 0 ≤ ε
  unit : ∀ p ∈ P, penalty β p ≤ 1
  bound : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ X →
    (∏ p ∈ P with p ∣ m, (1+penalty β p)) - 1 ≤ ε

variable {I : Finset ℚ} {P S : SetP} {β : Local} {D X ε u : ℝ} {x y : ℕ}

lemma cost_nn (β : Local) (S : SetP) : 0 ≤ cost β S :=
  prod_nonneg fun _ _ => by unfold penalty; positivity

lemma cost_eq (β : Local) (S : SetP) : cost β S = (period S:ℝ)*mult β S ^ 2 := by
  rw [cost,←mult_period,mult,mult,mult,←prod_pow,←prod_mul_distrib]
  rfl

lemma pieces_ne (hp : Primes P) (hI : Spectrum I P) {s : ℚ} (hs : s ∈ I) : pieces s ≠ ∅ := by
  intro he
  have hd := period_pieces hp (hI.period _ hs)
  rw [he,period,prod_empty] at hd
  have hr := hI.inside _ hs
  have hn : 0 ≤ s.num := Rat.num_nonneg.mpr hr.1
  have heq : (s.num:ℚ) = s := by simpa [←hd] using s.num_div_den
  have hu : s.num < 1 := by exact_mod_cast heq.trans_lt hr.2
  exact hI.away _ hs (by rw [←heq,show s.num=0 by omega]; simp)

lemma terms_sub (hp : Primes P) (hI : Spectrum I P) (hs : S ∈ terms I) : S ⊆ P := by
  obtain ⟨s,hm,rfl⟩ := mem_image.mp hs
  exact pieces_sub hp (hI.period _ hm)

lemma terms_card (hp : Primes P) (hI : Spectrum I P)
    (hD : 0 ≤ D) (hd : ∀ r ∈ I, (r.den:ℝ) ≤ D) : ((terms I).card:ℝ) ≤ D := by
  have hs : (terms I).card ≤ (Icc 1 ⌊D⌋₊).card := by
    apply card_le_card_of_injOn period
    · intro S hS
      obtain ⟨s,hm,rfl⟩ := mem_image.mp hS
      rw [period_pieces hp (hI.period _ hm)]
      exact mem_Icc.mpr ⟨s.den_pos,Nat.le_floor (hd s hm)⟩
    intro A ha B hb he
    have h := congrArg Nat.primeFactors he
    unfold period at h
    rwa [Nat.primeFactors_prod (hp.sub (terms_sub hp hI ha)),
      Nat.primeFactors_prod (hp.sub (terms_sub hp hI hb))] at h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hs
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hD)

namespace DiffBound
variable (b : DiffBound P β X ε)
include b

lemma on_diag (hI : Spectrum I P) (hD : 0 ≤ D)
    (hd : ∀ r ∈ I, (r.den:ℝ) ≤ D) (x : ℕ) :
    (∑ S ∈ terms I, collision β S x x) ≤ D := by
  apply le_trans _ (terms_card b.primes hI hD hd)
  rw [←nsmul_one,←sum_const]
  apply sum_le_sum
  intro S hS
  simp only [collision,ite_eq_left (Nat.ModEq.refl x),cost,mult]
  apply prod_le_one₀
  · intro p _
    unfold penalty; positivity
  exact fun p hp => b.unit p (terms_sub b.primes hI hS hp)

lemma off_diag (hI : Spectrum I P) (hx : (x:ℝ) ≤ X) (hy : (y:ℝ) ≤ X) (h : x ≠ y) :
    (∑ S ∈ terms I, collision β S x y) ≤ ε := by
  obtain ⟨m,hm,hsize,hdiv⟩ : ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ X ∧
      ∀ a : ℕ, x ≡ y [MOD a] → a ∣ m := by
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨y-x,by omega,(Nat.cast_le.mpr (Nat.sub_le ..)).trans hy,fun _ he => he.dvd'⟩
    exact ⟨x-y,by omega,(Nat.cast_le.mpr (Nat.sub_le ..)).trans hx,fun _ he => he.symm.dvd'⟩
  let A := P.filter (· ∣ m)
  have hcost : (∑ S ∈ A.powerset.erase ∅, cost β S) ≤ ε := by
    have he := b.bound m hm hsize
    rw [prod_one_add,←add_sum_erase _ _ (empty_mem_powerset A),prod_empty] at he
    unfold cost mult
    linarith
  unfold collision
  rw [←sum_filter]
  apply le_trans _ hcost
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => cost_nn ..)
  intro S hs
  obtain ⟨hs,hc⟩ := mem_filter.mp hs
  obtain ⟨s,hm,rfl⟩ := mem_image.mp hs
  refine mem_erase.mpr ⟨pieces_ne b.primes hI hm,mem_powerset.mpr ?_⟩
  intro p hp
  have hsub := pieces_sub b.primes (hI.period _ hm)
  have hpr := b.primes _ (hsub hp)
  exact mem_filter.mpr ⟨hsub hp,((b.primes.sub hsub).mem hpr |>.mp hp).trans (hdiv _ hc)⟩

lemma average (hI : Spectrum I P) (hD : 0 ≤ D) (hd : ∀ r ∈ I, (r.den:ℝ) ≤ D)
    {f : Mass} (ht : f.total = 1) (hs : f.On fun x => (x:ℝ) ≤ X) (hu : f.Cap u) :
    (∑ S ∈ terms I, f.avg (fun x => f.avg (collision β S x))) ≤ ε + u*D := by
  have single (x : ℕ) (hm : x ∈ f.carrier) :
      f.avg (fun y => ∑ S ∈ terms I, collision β S x y) ≤ ε + u*D := by
    have he : f.avg (fun y => if x = y then D else 0) = f.w x * D := by
      simp only [Mass.avg,mul_ite,mul_zero,sum_ite_eq,ite_eq_left hm]
    apply le_trans (b:= f.avg (fun y => ε + if x = y then D else 0))
    · apply f.avg_mono
      intro y hy
      split
      · next h =>
        subst y
        exact (b.on_diag hI hD hd x).trans (le_add_of_nonneg_left b.pos)
      simpa using b.off_diag hI (hs x hm) (hs y hy) (by assumption)
    rw [Mass.avg_add,Mass.avg_const,ht,one_mul,he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hu x hm) hD)
  have hh := f.avg_mono (g:=fun _ => ε + u*D) single
  rw [Mass.avg_const,ht,one_mul] at hh
  simp_rw [Mass.avg_sum] at hh
  exact hh

theorem energy (hI : Spectrum I P) (hD : 0 ≤ D) (hd : ∀ r ∈ I, (r.den:ℝ) ≤ D)
    {f : Mass} (ht : f.total = 1) (hs : f.On fun x => (x:ℝ) ≤ X) (hu : f.Cap u)
    {φ : ℚ → ℕ → ℂ}
    (hgrid : ∀ S ∈ terms I, f.energy (I.filter (fun r => pieces r = S)) φ ≤
      f.avg (fun x => f.avg (collision β S x))) :
    f.energy I φ ≤ ε + u*D := by
  have h : ∀ r ∈ I, pieces r ∈ terms I := fun _ hr => mem_image_of_mem _ hr
  rw [Mass.energy,←sum_fiberwise_of_maps_to h]
  exact (sum_le_sum hgrid).trans (b.average hI hD hd ht hs hu)

end DiffBound
end
end Goldbach.Shared
