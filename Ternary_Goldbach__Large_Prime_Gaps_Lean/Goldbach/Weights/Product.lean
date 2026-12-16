import Goldbach.Weights.Lift

/-! # CRT factorization of product moments over an arbitrary set of primes -/

namespace Goldbach.Weights
open Finset
noncomputable section

def period (P : Finset ℕ) := ∏ p ∈ P, p
def Primes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

variable {P T : Finset ℕ} {m n p : ℕ}

@[simp] lemma period_empty : period ∅ = 1 := prod_empty

lemma period_insert (hp : p ∉ P) : period (insert p P) = p * period P := prod_insert hp

lemma per_dvd (hs : T ⊆ P) : period T ∣ period P := prod_dvd_prod_of_subset _ _ _ hs

lemma dvd_per (hp : p ∈ P) : p ∣ period P := dvd_prod_of_mem _ hp

lemma Primes.pos (h : Primes P) : 0 < period P := prod_pos (fun _ hi => (h _ hi).pos)

lemma Primes.coprime (h : Primes P) (hp : p.Prime) (hn : p ∉ P) :
    p.Coprime (period P) :=
  Nat.Coprime.prod_right fun i hi => (Nat.coprime_primes hp (h _ hi)).mpr (by rintro rfl; contradiction)

lemma Primes.mem (h : Primes P) (hp : p.Prime) : p ∈ P ↔ p ∣ period P := by
  refine ⟨fun hh => dvd_per hh,fun hd => ?_⟩
  by_contra hn
  exact hp.coprime_iff_not_dvd.mp (h.coprime hp hn) hd

lemma Primes.congr (h : Primes P) (hh : ∀ p ∈ P, m ≡ n [MOD p]) : m ≡ n [MOD period P] := by
  induction P using Finset.induction_on with
  | empty => rw [period_empty]; exact Nat.modEq_one
  | @insert i I hi ih =>
    have h' : Primes I := fun _ ha => h _ (mem_insert_of_mem ha)
    rw [period_insert hi]
    exact (Nat.modEq_and_modEq_iff_modEq_mul
      (h'.coprime (h _ (mem_insert_self ..)) hi)).mp
      ⟨hh _ (mem_insert_self ..),ih h' (fun _ ha => hh _ (mem_insert_of_mem ha))⟩

lemma Primes.sub (h : Primes P) (ht : T ⊆ P) : Primes T := fun _ hi => h _ (ht hi)

lemma Primes.idempotents (h : Primes P) :
    ∃ E : ℕ → ℕ, (∀ p ∈ P, E p ≡ 1 [MOD p] ∧ period P ∣ E p * p) ∧
      (∑ p ∈ P, E p) ≡ 1 [MOD period P] := by
  classical
  have get : ∀ p ∈ P, ∃ z : ℕ, z ≡ 1 [MOD p] ∧ period (P.erase p) ∣ z := by
    intro p hp
    have hh := (h.sub (erase_subset p P)).coprime (h _ hp) (notMem_erase _ _)
    obtain ⟨t,_,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hh.symm (h _ hp).one_lt
    exact ⟨_,he.trans (Nat.mod_eq_of_lt (h _ hp).one_lt).symm,dvd_mul_right _ t⟩
  choose! E hE using get
  refine ⟨E,?_,h.congr ?_⟩
  · intro p hp
    refine ⟨(hE p hp).1,?_⟩
    have he : period P = period (P.erase p) * p := (prod_erase_mul _ _ hp).symm
    rw [he]
    exact Nat.mul_dvd_mul (hE p hp).2 dvd_rfl
  intro p hp
  rw [←sum_erase_add _ _ hp]
  have hd : p ∣ ∑ q ∈ P.erase p, E q := by
    apply dvd_sum
    intro q hq
    have hqp := mem_erase.mp hq
    exact (dvd_per (mem_erase.mpr ⟨hqp.1.symm,hp⟩)).trans (hE q hqp.2).2
  exact (Nat.add_modEq_right_iff.mpr hd).trans (hE p hp).1

namespace Law

lemma mean_congr (w : Law) (m : ℕ) {f g : ℕ → ℂ} (h : ∀ i ∈ w.region m, f i = g i) :
    w.mean m f = w.mean m g := by rw [mean,mean,sum_congr rfl h]

lemma sum_mean {ι : Type*} (w : Law) (m : ℕ) (S : Finset ι) (f : ι → ℕ → ℂ) :
    w.mean m (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, w.mean m (f i) := by
  simp only [mean,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

lemma const_mean (w : Law) (m : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    w.mean m (fun n => c * f n) = c * w.mean m f := by rw [mean,←mul_sum,mean,mul_div_assoc]

lemma mean_const (w : Law) (hm : 0 < m) (c : ℂ) : w.mean m (fun _ => c) = c := by
  have ht : ((w.region m).card:ℂ) ≠ 0 := by exact_mod_cast (w.card_pos hm).ne'
  rw [mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ ht]

lemma tensor (w : Law) (h : Primes P) (f : ℕ → ℕ → ℂ) :
    w.mean (period P) (fun n => ∏ p ∈ P, f p (n % p)) =
      ∏ p ∈ P, w.mean p (f p) := by
  induction P using Finset.induction_on with
  | empty => simp only [period_empty,prod_empty]; exact w.mean_const (by decide) _
  | @insert p P hp ih =>
    have h' := h.sub (subset_insert p P)
    have hpr := h _ (mem_insert_self p P)
    have hcop := h'.coprime hpr hp
    rw [period_insert hp,mul_comm p]
    have hv : ∀ n : ℕ, (∏ i ∈ insert p P, f i (n%i)) =
        (∏ i ∈ P, f i (n%i)) * f p (n%p) := fun n => by rw [prod_insert hp,mul_comm]
    simp_rw [hv]
    rw [w.product_mean hcop hpr.pos,prod_insert hp,ih h',mul_comm]
    · congr 1
      exact w.mean_congr p fun i hi => by
        rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1)]
    · intro a b hab
      apply prod_congr rfl
      intro i hi
      rw [show a%i=b%i from hab.of_dvd (dvd_per hi)]
    intro a b hab
    rw [show a%p=b%p from hab]

end Law
end
end Goldbach.Weights
