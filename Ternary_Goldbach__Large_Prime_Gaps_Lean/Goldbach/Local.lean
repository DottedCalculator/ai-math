import Goldbach.Arithmetic
import Goldbach.Ramsey
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Local classes for the second row

Only the signs modulo small primes enter the Ramsey colour. For a large
prime we can simply avoid one residue per edge and zero. For a single
target the Chinese remainder argument gives the full prime-power signs.
-/
namespace Goldbach
open Finset

variable {D g N z p a b k : ℕ}

/-- Assemble one prescription for each full prime-power divisor. -/
theorem crt_powers (D : ℕ) (hD : D ≠ 0) (val : ℕ → ℕ) :
    ∃ z : ℕ, ∀ p k : ℕ, p.Prime → p ^ k ∣ D →
      z ≡ val p [MOD p ^ k] := by
  let m := fun t => t ^ (D.factorization t)
  have hpos : ∀ t ∈ D.primeFactors, m t ≠ 0 :=
    fun _ ht => pow_ne_zero _ (Nat.prime_of_mem_primeFactors ht).ne_zero
  have hcop : Set.Pairwise (D.primeFactors : Set ℕ) (Function.onFun Nat.Coprime m) := by
    intro i hi j hj hij
    have pi := Nat.prime_of_mem_primeFactors hi
    have pj := Nat.prime_of_mem_primeFactors hj
    exact Nat.Coprime.pow _ _ (pi.coprime_iff_not_dvd.mpr fun hd =>
      hij (((Nat.dvd_prime pj).mp hd).resolve_left pi.ne_one))
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset val m D.primeFactors hpos hcop
  refine ⟨z,?_⟩
  intro t i ht hi
  cases i with
  | zero => simpa only [pow_zero] using (Nat.modEq_one (a:=z) (b:=val t))
  | succ i =>
    have hd := (dvd_pow_self t (Nat.succ_ne_zero i)).trans hi
    exact (hz _ (Nat.mem_primeFactors.mpr ⟨ht,hd,hD⟩)).of_dvd
      (pow_dvd_pow t ((ht.pow_dvd_iff_le_factorization hD).mp hi))

def AvoidAt (t N z : ℕ) : Prop := ¬ N ≡ 1 + z [MOD t]

/-- Compatibility on the primes dividing the supplemental modulus. -/
structure Compatible (D N z : ℕ) : Prop where
  unit : D.Coprime z
  avoid : ∀ t : ℕ, t.Prime → t ∣ D → AvoidAt t N z
  symmetric : D.Coprime (N-2) → z ≡ 1 [MOD D]

lemma avoid_plus (hN : 2 ≤ N) (hn : ¬p ∣ N-2) : AvoidAt p N 1 := by
  intro he
  exact hn ((Nat.modEq_iff_dvd' hN).mp he.symm)

lemma avoid_minus (hp : p.Prime) (hN : 2 ≤ N) (ho : Odd N)
    (hd : p ∣ N-2) (hz : p ∣ z + 1) : AvoidAt p N z := by
  intro he
  have hdN : p ∣ N := (he.dvd_iff dvd_rfl).mpr (by rwa [add_comm])
  have hp2 : p ∣ 2 := by simpa [Nat.sub_sub_self hN] using Nat.dvd_sub hdN hd
  have heq := ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
  subst p
  rw [Nat.odd_iff] at ho
  omega

lemma Signs.compatible (h : Signs N D z) (hN : 2 ≤ N) (ho : Odd N) :
    Compatible D N z := by
  have step : ∀ t : ℕ, t.Prime → t ∣ D → ¬ t ∣ z ∧ AvoidAt t N z := by
    intro t ht hd
    have hs := h t 1 ht (by simpa)
    simp only [pow_one] at hs
    by_cases hb : t ∣ N-2
    · have hneg := hs.2 hb
      exact ⟨fun htz => ht.not_dvd_one ((Nat.dvd_add_iff_right htz).mpr hneg),
        avoid_minus ht hN ho hb hneg⟩
    · have hpos := hs.1 hb
      exact ⟨fun htz => ht.not_dvd_one ((hpos.dvd_iff dvd_rfl).mp htz),
        fun he => avoid_plus hN hb (he.trans (hpos.add_left _))⟩
  refine ⟨Nat.coprime_of_dvd fun t ht hd => (step _ ht hd).1,
    fun t ht hd => (step _ ht hd).2,?_⟩
  intro hc
  by_cases hzero : z = 0
  · subst z
    have hu : D.Coprime 0 := Nat.coprime_of_dvd fun t ht hd => (step _ ht hd).1
    have hD : D = 1 := by simpa using hu
    subst D; exact Nat.modEq_one
  exact (symmetric_iff_modEq (by omega)).mp (h.symmetric hc)

theorem signed_class (D N : ℕ) (hD : 0 < D) : ∃ z, Signs N D z := by
  let val := fun t => if t ∣ N - 2 then D - 1 else 1
  obtain ⟨z,hz⟩ := crt_powers D hD.ne' val
  refine ⟨z,?_⟩
  intro t a ht hd
  have hv := hz t a ht hd
  constructor
  · intro hn; simpa [val,hn] using hv
  · intro hn
    have he := hv.add_right 1
    rw [show val t + 1 = D by simp [val,hn,Nat.sub_add_cancel hD]] at he
    exact (he.dvd_iff dvd_rfl).mpr hd

/-- A bounded collection of requests cannot exclude every nonzero residue
at a prime larger than its cardinality plus one. -/
lemma avoid_many {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hp : F.card + 1 < p) :
    ∃ z : ℕ, ¬ p ∣ z ∧ ∀ i ∈ F, AvoidAt p (f i) z := by
  classical
  let bad := insert (1 % p) (F.image (fun i => f i % p))
  have hc : bad.card < (range p).card := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)) hp
  obtain ⟨a,ha,hna⟩ := exists_mem_notMem_of_card_lt_card hc
  have ha' := mem_range.mp ha
  let z := a + p - 1
  have he : 1 + z ≡ a [MOD p] := by
    rw [show 1 + z = a + p by dsimp [z]; omega]
    exact Nat.add_modulus_modEq_iff.mpr .rfl
  have hr : (1 + z) % p = a := Eq.trans he (Nat.mod_eq_of_lt ha')
  refine ⟨z,?_,?_⟩
  · intro hz
    have hu : 1 + z ≡ 1 [MOD p] := Nat.add_modEq_left_iff.mpr hz
    apply hna
    exact mem_insert.mpr (Or.inl (hr.symm.trans hu))
  intro i hi hi'
  apply hna
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,hi,Eq.trans hi' hr⟩))

abbrev RequestColor (J : ℕ) := Bool × (Fin J → Bool)

def requestColor (D J N : ℕ) : RequestColor J :=
  (decide (D.Coprime (N-2)), fun t => decide (t.val ∣ N-2))

/-- A simultaneous local solution for all edges in a monochromatic set.
For small primes use a common sign. At a large prime pigeonhole the
excluded residues. If the colour demands full symmetry, use 1 throughout. -/
theorem common_class {ι : Type*} {J : ℕ} (F : Finset ι) (f : ι → ℕ)
    (hD : 0 < D) (hsize : F.card + 1 < J)
    (hv : ∀ i ∈ F, 2 ≤ f i ∧ Odd (f i))
    (c : RequestColor J) (hc : ∀ i ∈ F, requestColor D J (f i) = c) :
    ∃ z, D.Coprime z ∧ ∀ i ∈ F, Compatible D (f i) z := by
  by_cases hfull : c.1 = true
  · refine ⟨1, Nat.coprime_one_right _, fun i hi => ?_⟩
    have hco : D.Coprime (f i - 2) := by
      have he := congrArg Prod.fst (hc i hi)
      simpa [requestColor,hfull] using he
    exact ⟨Nat.coprime_one_right _, fun t ht hd => avoid_plus (hv i hi).1
      (ht.coprime_iff_not_dvd.mp (hco.of_dvd_left hd)), fun _ => .rfl⟩
  have local_sol : ∀ t : ℕ, ∃ a : ℕ, t.Prime →
      ¬ t ∣ a ∧ ∀ i ∈ F, AvoidAt t (f i) a := by
    intro t
    by_cases hs : t < J
    · have flag : ∀ i ∈ F, t ∣ f i - 2 ↔ c.2 ⟨t,hs⟩ = true := by
        intro i hi
        have he := congrArg (fun e : RequestColor J => e.2 ⟨t,hs⟩) (hc i hi)
        rw [← he]
        simp only [requestColor,decide_eq_true_eq]
      by_cases hb : c.2 ⟨t,hs⟩ = true
      · refine ⟨t-1, fun ht => ?_⟩
        have hz : t ∣ (t - 1) + 1 := by rw [Nat.sub_add_cancel ht.one_le]
        exact ⟨fun hd => ht.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hz),
          fun i hi => avoid_minus ht (hv _ hi).1 (hv _ hi).2 ((flag _ hi).mpr hb) hz⟩
      exact ⟨1,fun ht => ⟨ht.not_dvd_one,
        fun i hi => avoid_plus (hv _ hi).1 (fun h => hb ((flag _ hi).mp h))⟩⟩
    obtain ⟨a,ha⟩ := avoid_many F f (hsize.trans_le (le_of_not_gt hs))
    exact ⟨a, fun _ => ha⟩
  choose val hval using local_sol
  obtain ⟨z,hz⟩ := crt_powers D hD.ne' val
  have he : ∀ t : ℕ, t.Prime → t ∣ D → z ≡ val t [MOD t] :=
    fun t ht hd => by simpa using hz t 1 ht (by simpa)
  have hu : D.Coprime z := Nat.coprime_of_dvd fun t ht hd htz =>
    (hval t ht).1 (((he _ ht hd).dvd_iff dvd_rfl).mp htz)
  refine ⟨z,hu,fun i hi => ⟨hu,?_,?_⟩⟩
  · intro t ht hd hn
    exact (hval t ht).2 i hi (hn.trans ((he _ ht hd).add_left _))
  · intro h
    exfalso
    apply hfull
    rw [← hc i hi]
    simpa only [requestColor,decide_eq_true_eq] using h

end Goldbach
