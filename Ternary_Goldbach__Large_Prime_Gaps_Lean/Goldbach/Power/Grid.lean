import Goldbach.Power.Routes

/-! # The finite system of offsets at a single scale -/
namespace Goldbach.Power
open Finset Triple
noncomputable section
open Classical

structure Grid (k b G : ℕ) (S : Finset ℕ) (E : Finset Route) : Prop where
  zero : 0 ∈ S
  positions : ∀ e ∈ E, Positions S e
  select : Selection k S E
  small : ∀ p : ℕ, p.Prime → p ≤ 2*S.card → p ∣ G
  common : ∀ w ∈ S, G ∣ w
  deep : ∀ p a : ℕ, p.Prime → p ∣ G → ∀ e ∈ E, p^a ∣ e.g^b → p^a ∣ e.u ∧ p^a ∣ e.z
  unique : ∀ p : ℕ, p.Prime → ¬p ∣ G → ∀ e ∈ E, p ∣ e.g → ∀ e' ∈ E, p ∣ e'.g → e = e'
  safe : ∀ p : ℕ, p.Prime → ¬p ∣ G → ∀ e ∈ E, p ∣ e.g → ∀ w ∈ S, ∀ v ∈ S,
    ¬w+1 ≡ v [MOD p]

lemma vertex_mem {ι : Type} {V : Finset (Vec ι)} {E : Finset (Link ι)} {v : Vec ι}
    (h : v ∈ V) : v ∈ offsets V E :=
  mem_insert_of_mem (mem_union_left _ h)

variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Finset (Vec ι)} {E : Finset (Link ι)}
  {k m b G : ℕ} {A : Vec ι} {t : ℕ}

def value (A B : Vec ι) (t : ℕ) (v : Vec ι) := (aff A B t v).natAbs

lemma grid (P : Pattern V E k m) (hm : 2 ≤ m) (hr : ramseySize (Fintype.card Bool) k ≤ m)
    (hb : 0 < b) (hG : ∀ p : ℕ, p.Prime → p ≤ 2*(offsets V E).card → p ∣ G)
    (ha : Deep G b A)
    (hs : Separation G (directions E) (differences (offsets V E)) (aff A (base G b) t))
    (hpos : ∀ v ∈ offsets V E, v ≠ 0 → 0 < aff A (base G b) t v) :
    Grid k b G ((offsets V E).image (value A (base G b) t))
      (E.image (route (value A (base G b) t))) := by
  let B : Vec ι := base G b
  let f := value A B t
  let W := offsets V E
  let S := W.image f
  have cast (v : Vec ι) (hv : v ∈ W) : (f v:ℤ) = aff A B t v := by
    refine Int.natAbs_of_nonneg ?_
    by_cases h : v = 0
    · simp [h,aff]
    exact (hpos _ hv h).le
  have add (v w : Vec ι) (hv : v ∈ W) (hw : w ∈ W) (h : v+w ∈ W) :
      f (v+w) = f v+f w := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,cast _ h,cast _ hv,cast _ hw,aff_add]
  have step (e : Link ι) (he : e ∈ E) : Positions S (route f e) ∧
      f (e.z+e.h) = f e.z + f e.h ∧ f (e.u+e.h) = f e.u + f e.h := by
    have hz : e.z ∈ W := point_mem he (by simp [points])
    have hu : e.u ∈ W := point_mem he (by simp [points])
    have hh : e.h ∈ W := point_mem he (by simp [points])
    have hzh : e.z+e.h ∈ W := point_mem he (by simp [points])
    have huh : e.u+e.h ∈ W := point_mem he (by simp [points])
    have hzu : e.z+e.u ∈ W := point_mem he (by simp [points])
    have hzuh : e.z+e.u+e.h ∈ W := point_mem he (by simp [points])
    have h₁ := add _ _ hz hh hzh
    have h₂ := add _ _ hu hh huh
    refine ⟨?_,h₁,h₂⟩
    have hg := hpos e.h hh (lead_dirs P _ (in_dirs he)).nonzero
    refine ⟨Int.natAbs_pos.mpr hg.ne',mem_image_of_mem f hu,?_,mem_image_of_mem f hz,?_,?_,?_⟩
    · exact mem_image.mpr ⟨_,huh,h₂⟩
    · exact mem_image.mpr ⟨_,hzh,h₁⟩
    · exact mem_image.mpr ⟨_,hzu,add _ _ hz hu hzu⟩
    exact mem_image.mpr ⟨_,hzuh,by rw [add _ _ hzu hh hzuh,add _ _ hz hu hzu]; rfl⟩
  refine ⟨mem_image.mpr ⟨0,zero_mem,by simp [value,aff]⟩,?_,
    select_routes P hm hr f (fun _ hv => mem_image_of_mem _ (vertex_mem hv)) step,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    exact (step r hr).1
  · exact fun p hp h => hG p hp (h.trans (Nat.mul_le_mul_left _ card_image_le))
  · intro w hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact Int.natCast_dvd.mp (ha.all t v)
  · intro p a hp hd e he hpow
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    obtain ⟨i,hi,hz,hu⟩ := (P.dir _ hr).top
    have h := strip_power (a:=a) (b:=b) hp hd (ha.top hb hi t) hpow
    have low (x : Vec ι) (hx : Below x i) : p^a ∣ f x := by
      have h' := ha.low hx t
      rw [←Nat.cast_pow] at h'
      exact h.trans (Int.natCast_dvd.mp h')
    exact ⟨low _ hu,low _ hz⟩
  · intro p hp hd e he h e' he' h'
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    obtain ⟨r',hr',rfl⟩ := mem_image.mp he'
    exact congrArg (route f) (P.unique _ hr _ hr'
      (hs.unique p hp hd _ (in_dirs hr) (Int.natCast_dvd.mpr h)
        _ (in_dirs hr') (Int.natCast_dvd.mpr h')))
  intro p hp hd e he h w hw v hv hm'
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  apply hs.safe p hp hd _ (in_dirs hr) (Int.natCast_dvd.mpr h) _ (in_diff hx hy)
  have hh : (p:ℤ) ∣ ↑(f x+1 : ℕ) - ↑(f y) := Nat.modEq_iff_dvd.mp hm'.symm
  rw [Nat.cast_add,Nat.cast_one,cast _ hx,cast _ hy] at hh
  rw [aff_sub,sub_add_eq_add_sub]
  exact hh

end
end Goldbach.Power
