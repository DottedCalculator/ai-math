import Goldbach.Power.Levels

/-! # Separating directions and forbidden residues

For a direction h and an offset v, the determinant is the value of the
slope form on B(h)v − (B(v)+c)h. When c=1 this vector is nonzero even
when v is parallel to h, as its image under B is −B(h).
-/
namespace Goldbach.Power
open Finset
noncomputable section
open Classical
variable {ι : Type} [Fintype ι]

def cross (B h v : Vec ι) (c : ℤ) : Vec ι :=
  (fun i => dot B h * v i) - (fun i => (dot B v+c) * h i)

lemma dot_cross (A B h v : Vec ι) (c : ℤ) :
    dot A (cross B h v c) = dot B h * dot A v - (dot B v+c) * dot A h := by
  rw [cross,dot_sub,dot_scale,dot_scale]

lemma common_factor {p : ℕ} {A B h v : Vec ι} {t : ℕ} {c : ℤ}
    (hh : (p:ℤ) ∣ aff A B t h) (hv : (p:ℤ) ∣ aff A B t v + c) :
    (p:ℤ) ∣ dot A (cross B h v c) := by
  rw [dot_cross,show dot B h * dot A v - (dot B v+c) * dot A h =
    aff A B t h * dot A v - (aff A B t v + c) * dot A h by unfold aff; ring]
  exact dvd_sub (dvd_mul_of_dvd_left hh _) (dvd_mul_of_dvd_left hv _)

lemma cross_one {B h : Vec ι} (hh : dot B h ≠ 0) (v : Vec ι) : cross B h v 1 ≠ 0 := by
  intro he
  have ht := dot_cross B B h v 1
  rw [he,dot_zero] at ht
  rw [add_mul,one_mul,mul_comm (dot B h)] at ht
  omega

variable [LinearOrder ι]

lemma cross_zero {B h v : Vec ι} (hh : Leading h) (hv : Leading v)
    (hb : dot B h ≠ 0) (hb' : dot B v ≠ 0) (hne : h ≠ v) : cross B h v 0 ≠ 0 := by
  obtain ⟨i,hi,hi'⟩ := hh
  obtain ⟨j,hj,hj'⟩ := hv
  intro he
  have ht (l : ι) : dot B h * v l = dot B v * h l := by
    simpa [cross,sub_eq_zero] using congrFun he l
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact hb (by simpa [hi' j hij,hj] using ht j)
  · have heq : dot B h = dot B v := by simpa [hi,hj] using ht i
    apply hne
    funext l
    have hl := ht l
    rw [heq] at hl
    exact (mul_left_cancel₀ hb' hl).symm
  exact hb' (by simpa [hj' i hij,hi] using (ht i).symm)

def offPrimes (G : ℕ) (A : Vec ι) (S : Finset (Vec ι)) :=
  (S.biUnion fun v => (dot A v).natAbs.primeFactors).filter fun p => ¬p ∣ G

omit [LinearOrder ι] in
lemma in_offPrimes {A v : Vec ι} {S : Finset (Vec ι)} {p G : ℕ}
    (hp : p.Prime) (hg : ¬p ∣ G) (hv : v ∈ S) (hne : dot A v ≠ 0)
    (hd : (p:ℤ) ∣ dot A v) : p ∈ offPrimes G A S :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,hv,Nat.mem_primeFactors.mpr
    ⟨hp,Int.natCast_dvd.mp hd,Int.natAbs_ne_zero.mpr hne⟩⟩,hg⟩

omit [LinearOrder ι] in
lemma off_spec {A : Vec ι} {S : Finset (Vec ι)} {p G : ℕ} (h : p ∈ offPrimes G A S) :
    p.Prime ∧ ¬p ∣ G := by
  obtain ⟨h,hg⟩ := mem_filter.mp h
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
  exact ⟨Nat.prime_of_mem_primeFactors hv,hg⟩

structure Separation (G : ℕ) (H Z : Finset (Vec ι)) (f : Vec ι → ℤ) : Prop where
  unique : ∀ p : ℕ, p.Prime → ¬p ∣ G → ∀ h ∈ H, (p:ℤ) ∣ f h →
    ∀ v ∈ H, (p:ℤ) ∣ f v → h = v
  safe : ∀ p : ℕ, p.Prime → ¬p ∣ G → ∀ h ∈ H, (p:ℤ) ∣ f h →
    ∀ v ∈ Z, ¬(p:ℤ) ∣ f v + 1

def tests (B : Vec ι) (H Z : Finset (Vec ι)) :=
  H.biUnion fun h => H.image (fun v => cross B h v 0) ∪ Z.image (fun v => cross B h v 1)

theorem separate {G b : ℕ} (hg : 0 < G) (hg₂ : 2 ∣ G) (hb : 0 < b)
    (H Z W : Finset (Vec ι)) (hh : ∀ h ∈ H, Leading h)
    (hs : ∀ p : ℕ, p.Prime → ¬p ∣ G → H.card < p) :
    ∃ (A : Vec ι) (l d : ℕ), 0 < d ∧ Deep G b A ∧ Oriented A (W ∪ H ∪ Z) ∧
      ∀ j : ℕ, Separation G H Z (aff A (base G b) (l+d*j)) := by
  let B : Vec ι := base G b
  let T := tests B H Z
  let S := W ∪ H ∪ Z ∪ T
  have hB (h : Vec ι) (hh' : h ∈ H) : dot B h ≠ 0 := top_ne_zero (hh h hh') hg₂ hg hb
  obtain ⟨A,hA,ho,havoid⟩ := orient S H (G^height ι b) (pow_pos hg _)
    (offPrimes G B H) (fun p hp =>
      let ⟨ht,hu⟩ := off_spec hp
      ⟨ht,hs _ ht hu,fun h => hu (ht.dvd_of_dvd_pow h)⟩) hh
  obtain ⟨l,d,hd,hld⟩ := avoid_progression H (dot A) (dot B) (offPrimes G A T) (by
    intro p hp
    obtain ⟨ht,hu⟩ := off_spec hp
    exact ⟨ht,hs _ ht hu,fun h hm ha he =>
      havoid h hm p (in_offPrimes ht hu hm (hB h hm) he) ha⟩)
  refine ⟨A,l,d,hd,?_,fun v hv => ho _ (mem_union_left T hv),?_⟩
  · simpa only [Deep,Nat.cast_pow] using hA
  intro j
  have step (p : ℕ) (hp : p.Prime) (hg' : ¬p ∣ G) (h : Vec ι) (hm : h ∈ H)
      (hdh : (p:ℤ) ∣ aff A B (l+d*j) h) (v : Vec ι) (c : ℤ)
      (hc : cross B h v c ∈ T) (hne : cross B h v c ≠ 0)
      (hdv : (p:ℤ) ∣ aff A B (l+d*j) v + c) : False :=
    hld j p (in_offPrimes hp hg' hc (ho _ (mem_union_right _ hc) hne).1
      (common_factor hdh hdv)) h hm hdh
  constructor
  · intro p hp hg' h hm hdh v hv hdv
    by_contra hne
    exact step p hp hg' h hm hdh v 0
      (mem_biUnion.mpr ⟨h,hm,mem_union_left _ (mem_image_of_mem _ hv)⟩)
      (cross_zero (hh h hm) (hh v hv) (hB h hm) (hB v hv) hne) (by rwa [add_zero])
  intro p hp hg' h hm hdh v hv
  exact step p hp hg' h hm hdh v 1
    (mem_biUnion.mpr ⟨h,hm,mem_union_right _ (mem_image_of_mem _ hv)⟩)
    (cross_one (hB h hm) v)

end
end Goldbach.Power
