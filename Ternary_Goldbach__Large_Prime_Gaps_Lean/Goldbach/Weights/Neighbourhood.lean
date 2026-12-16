import Goldbach.Weights.Sites
import Goldbach.Wheel

/-! # From all missed-label tests to a clean interval -/
namespace Goldbach.Weights
open Finset
noncomputable section

def sites (L : Line) (R : ℕ) := roughOffsets L.Q (minusMod L.Q L.A R) (2*R+1)
def neighbours (L : Line) (R : ℕ) := (sites L R).erase R

variable {L : Line} {R i s t : ℕ}

lemma site_mod (L : Line) (R i t : ℕ) (h : R ≤ L.val t) :
    site L R i t ≡ minusMod L.Q L.A R + i [MOD L.Q] := by
  apply Nat.ModEq.add_right_cancel' R
  rw [site,Nat.sub_add_cancel (by omega : R ≤ L.val t+i),add_right_comm _ i R]
  have hh : L.val t ≡ L.A [MOD L.Q] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_right L.Q t)
  exact (hh.trans (minusMod_spec L.pos _ _).symm).add_right i

lemma site_units (h : R ≤ L.val t) (hi : i ≤ 2*R) :
    i ∈ sites L R ↔ L.Q.Coprime (site L R i t) := by
  have he := (site_mod L R i t h).gcd_eq
  rw [sites,roughOffsets,mem_filter,mem_range, and_iff_right (show i<2*R+1 by omega)]
  rw [Nat.coprime_comm, Nat.coprime_comm (n:=L.Q) (m:=site L R i t),
    Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,he]

lemma mem_sites_of_prime (h : R ≤ L.val t) (hl : L.val t ≤ s + R) (hu : s ≤ L.val t + R)
    (hq : L.Q < s) (hs : s.Prime) :
    ∃ i ∈ sites L R, s = site L R i t := by
  let i := s+R-L.val t
  have he : s = site L R i t := by unfold site i; omega
  refine ⟨i,(site_units h (by unfold i; omega)).mpr ?_,he⟩
  rw [←he]
  exact Nat.coprime_comm.mp (hs.coprime_iff_not_dvd.mpr
    fun hd => hq.not_ge (Nat.le_of_dvd L.pos hd))

lemma width_sites (hi : i ∈ sites L R) : i ≤ 2*R :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

lemma site_centre (h : R ≤ L.val t) : site L R R t = L.val t := by
  unfold site; omega

lemma outside (hi : i ∈ neighbours L R) : i ≠ R ∧ i ≤ 2*R :=
  ⟨(mem_erase.mp hi).1,width_sites (mem_erase.mp hi).2⟩

lemma close_iff (c : ℝ) (hc : 0 ≤ c) (m n : ℕ) :
    |(m:ℝ)-n| ≤ c ↔ m ≤ n + ⌊c⌋₊ ∧ n ≤ m + ⌊c⌋₊ := by
  rw [abs_sub_le_iff]
  have haux (a b : ℕ) : (a:ℝ) - b ≤ c ↔ a ≤ b + ⌊c⌋₊ := by
    by_cases h : b ≤ a
    · rw [← Nat.cast_sub h,←Nat.le_floor_iff hc]
      omega
    have h' : (a:ℝ) ≤ b := by exact_mod_cast (le_of_not_ge h)
    constructor <;> intro
    · omega
    linarith
  rw [haux,haux]

lemma isolated_of_neighbours {c : ℝ} (hc : 0 ≤ c) (h : ⌊c⌋₊ ≤ L.val t)
    (hb : L.Q + ⌊c⌋₊ < L.val t)
    (he : ∀ i ∈ neighbours L ⌊c⌋₊, ¬ Nat.Prime (site L ⌊c⌋₊ i t)) :
    Isolated (L.val t) c := by
  intro s hs hne
  by_contra! hsmall
  obtain ⟨hu,hl⟩ := (close_iff _ hc _ _).mp hsmall
  obtain ⟨i,hi,eq⟩ := mem_sites_of_prime h hl hu (by omega) hs
  exact he i (mem_erase.mpr ⟨fun he' => hne (eq.trans (by rw [he']; exact site_centre h)),hi⟩) (eq ▸ hs)

lemma small_sep {p i j : ℕ} (hi : i < p) (hj : j < p) (he : i ≡ j [MOD p]) : i = j :=
  he.eq_of_lt_of_lt hi hj

theorem third_ready {D : Design} {r : Flag → ℕ} (H : RootData D.P L R r)
    (hu : L.A.Coprime L.Q) (hj : (neighbours L R).card ≤ D.h)
    (hsize : ∀ p ∈ D.B, 2*R < p) :
    RegularRoots D.P (D.FlagsAt ∅ (neighbours L R)) r (.prime L hu) := by
  let V := D.FlagsAt ∅ (neighbours L R)
  have hh {j p : ℕ} (h : (j,p) ∈ V) : j ∈ neighbours L R ∧ p ∈ D.B := by
    simpa [V,Design.FlagsAt] using h
  have sep : Separated D.P V := by
    intro p _ i j hi hj he
    exact he.eq_of_lt_of_lt ((outside (hh hi).1).2.trans_lt (hsize p (hh hi).2))
      ((outside (hh hj).1).2.trans_lt (hsize p (hh hj).2))
  apply D.env.roots (D.fits (by simp) hj) _ (H.injective sep)
  rintro p hp ⟨j,q⟩ hq
  obtain ⟨hm,he⟩ := mem_slice.mp hq
  change q = p at he
  subst q
  obtain ⟨hj,hb⟩ := hh hm
  refine mem_filter.mpr ⟨mem_range.mpr (H.lt p hp j),?_⟩
  apply (D.env.primes _ hp).coprime_iff_not_dvd.mpr
  intro hd
  have hcong := (H.hit p hp j _).mp (Nat.mod_eq_of_lt (H.lt p hp j))
  have hjr : j ≡ R [MOD p] := by
    have hzero := hd.modEq_zero_nat.add_right j
    rw [zero_add] at hzero
    exact hzero.symm.trans hcong
  obtain ⟨hne,hle⟩ := outside hj
  exact hne (hjr.eq_of_lt_of_lt (hle.trans_lt (hsize _ hb)) (by linarith [hsize _ hb]))

end
end Goldbach.Weights
