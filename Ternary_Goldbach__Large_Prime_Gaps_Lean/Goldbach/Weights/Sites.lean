import Goldbach.Weights.Cap
import Goldbach.Exclusions

/-!
# Affine sites and roots, including negative shifts

The centre is L.val t. The site numbered i has value L.val t + i - R.
All offsets are unsigned. The nontruncation checks below keep the
arithmetic in ℕ even for a reflected row.
-/
namespace Goldbach.Weights
open Finset
noncomputable section

def site (L : Line) (R i t : ℕ) := L.val t + i - R

/-- One root per shift and prime. It is uniform in the integer index. -/
structure RootData (P : Finset ℕ) (L : Line) (R : ℕ) (r : Flag → ℕ) : Prop where
  lt : ∀ p ∈ P, ∀ i : ℕ, r (i,p) < p
  hit : ∀ p ∈ P, ∀ i n : ℕ, n%p = r (i,p) ↔ L.val n + i ≡ R [MOD p]

variable {P B I J : Finset ℕ} {L : Line} {R n t i p : ℕ} {r : Flag → ℕ}

lemma roots_exist (hp : Primes P) (hc : ∀ p ∈ P, ¬p ∣ L.Q) (R : ℕ) :
    ∃ r, RootData P L R r := by
  have h : ∀ (i p : ℕ), p ∈ P → ∃ z < p, ∀ n, n%p = z ↔ L.val n + i ≡ R [MOD p] := by
    intro i p hm
    let M : Line := ⟨minusMod p (L.A+i) R,L.Q,L.pos⟩
    have hpr := hp _ hm
    obtain ⟨z,hz,hroot⟩ := unique_root M hpr.pos (hpr.coprime_iff_not_dvd.mpr (hc p hm))
    refine ⟨z,hz,fun n => ?_⟩
    have he : M.val n + R ≡ L.val n + i [MOD p] := by
      change minusMod p (L.A+i) R + L.Q*n + R ≡ L.A + L.Q*n + i [MOD p]
      rw [add_right_comm _ _ R, add_right_comm L.A]
      exact (minusMod_spec hpr.pos _ _).add_right _
    have hq : n%p = z ↔ n ≡ z [MOD p] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hz]
    rw [hq,←hroot,←Nat.modEq_zero_iff_dvd]
    exact ⟨fun hh => he.symm.trans (by simpa only [zero_add] using hh.add_right R),
      fun hh => Nat.ModEq.add_right_cancel' R (by rw [zero_add]; exact he.trans hh)⟩
  choose! v hv hv' using h
  exact ⟨fun x => v x.1 x.2,fun p hm i => hv i p hm,fun p hm i n => hv' i p hm n⟩

lemma RootData.divides (H : RootData P L R r) (hp : p ∈ P) (h : R ≤ L.val t + i) :
    t % p = r (i,p) ↔ p ∣ site L R i t := by
  rw [H.hit _ hp, Nat.ModEq.comm,Nat.modEq_iff_dvd' h]
  rfl

lemma RootData.same (H : RootData P L R r) (hp : p ∈ P) (i j : ℕ)
    (he : r (i,p) = r (j,p)) : i ≡ j [MOD p] := by
  have h₁ := (H.hit p hp i _).mp (Nat.mod_eq_of_lt (H.lt p hp i))
  have h₂ := (H.hit p hp j _).mp ((Nat.mod_eq_of_lt (H.lt p hp i)).trans he)
  exact Nat.ModEq.add_left_cancel' _ (h₁.trans h₂.symm)

lemma RootData.hits (H : RootData P L R r) (ht : R ≤ L.val t) {X : ℝ}
    (hl : ∀ i ∈ I, 0 < site L R i t ∧ (site L R i t:ℝ) ≤ X) (hs : B ⊆ P) :
    Hits B I r t (Real.log X) := by
  intro i hi
  obtain ⟨hpos,hx⟩ := hl i hi
  exact ⟨_,hpos,Real.log_le_log (by exact_mod_cast hpos) hx,
    fun p hp => (H.divides (i:=i) (hs hp) (by omega)).mp⟩

lemma RootData.prime_miss (hP : Primes P) (H : RootData P L R r) (hs : B ⊆ P) (h : R ≤ L.val t)
    (hbig : ∀ p ∈ P, p < site L R i t) (hprime : Nat.Prime (site L R i t)) :
    Miss B r i t := by
  intro p hp he
  have hdiv := (H.divides (i:=i) (hs hp) (by omega)).mp he
  have heq := (Nat.dvd_prime hprime).mp hdiv
  exact heq.elim (fun h1 => (hP _ (hs hp)).ne_one h1)
    (fun he => (hbig _ (hs hp)).ne he)

def Separated (P : Finset ℕ) (U : Flags) :=
  ∀ p ∈ P, ∀ i j : ℕ, (i,p) ∈ U → (j,p) ∈ U → i ≡ j [MOD p] → i = j

variable {U V : Flags}

lemma RootData.injective (H : RootData P L R r) (hs : Separated P U)
    (p : ℕ) (hp : p ∈ P) : Set.InjOn r (col U p) := by
  rintro ⟨i,q⟩ hi ⟨j,s⟩ hj he
  obtain ⟨hi',hq'⟩ := mem_slice.mp hi
  change q = p at hq'
  subst p
  obtain ⟨hj,hh⟩ := mem_slice.mp hj
  change s = q at hh
  subst s
  exact Prod.ext (hs q hp i j hi' hj (H.same hp i j he)) rfl

lemma RootData.ordinary (H : RootData P L R r) (p : ℕ) (hp : p ∈ P) (i : Flag)
    (hi : i ∈ col U p) : r i ∈ Law.ordinary.region p := by
  rcases i with ⟨a,b⟩
  have h : b = p := (mem_slice.mp hi).2
  subst b
  rw [Law.ordinary_region]
  exact mem_range.mpr (H.lt _ hp _)

/-- A tested positive coordinate is absent under its prime law. -/
lemma RootData.miss_under_prime (H : RootData P L R r)
    (hp : Primes P) {M : Line} (hM : M.A.Coprime M.Q)
    (he : ∀ n, M.val n + R = L.val n + i)
    (hn : n ∈ (Law.prime M hM).region (period P)) : Miss P r i n := by
  intro p hm hh
  have hc : (period P).Coprime (M.val n) := (mem_filter.mp hn).2
  have heq := (H.hit _ hm _ _).mp hh
  rw [←he] at heq
  exact (hp _ hm).coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_per hm))
    (Nat.add_modEq_right_iff.mp heq)

/-- Other roots remain in the allowed residues when the tested label
has been removed from the polynomial. -/
lemma RootData.prime_mem (H : RootData P L R r) (hp : Primes P)
    {M : Line} (hM : M.A.Coprime M.Q) (he : ∀ n, M.val n + R = L.val n + i)
    (hs : Separated P U) (hsub : V ⊆ U)
    (hI : ∀ p ∈ P, (i,p) ∈ U) (hV : ∀ p ∈ P, (i,p) ∉ V)
    (p : ℕ) (hm : p ∈ P) (j : Flag) (hj : j ∈ col V p) :
    r j ∈ (Law.prime M hM).region p := by
  rcases j with ⟨j,q⟩
  obtain ⟨hj,hh⟩ := mem_slice.mp hj
  change q = p at hh
  subst q
  refine mem_filter.mpr ⟨mem_range.mpr (H.lt _ hm j),?_⟩
  apply (hp p hm).coprime_iff_not_dvd.mpr
  intro hd
  have h : L.val (r (j,p)) + i ≡ R [MOD p] := by
    rw [←he]
    exact Nat.add_modEq_right_iff.mpr hd
  have heq := (H.hit p hm i _).mpr h
  rw [Nat.mod_eq_of_lt (H.lt _ hm j)] at heq
  have hij := hs p hm j i (hsub hj) (hI p hm) (H.same hm j i heq)
  exact hV p hm (hij ▸ hj)

end
end Goldbach.Weights
