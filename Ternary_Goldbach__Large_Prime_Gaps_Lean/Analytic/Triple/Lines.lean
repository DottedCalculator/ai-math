import Goldbach.Triple.Classes
import Analytic.Triple.Assembly

/-! # Placing the rows on three disjoint intervals -/
namespace Goldbach.Triple
open Finset Real Weights
noncomputable section

def indexSize (X : ℝ) (q : ℕ) := ⌊X/(1000*q)⌋₊

structure Dimensions (X : ℝ) (A q v : ℕ) : Prop where
  pos : 0 < X
  mod_pos : 0 < q
  small : (q:ℝ) ≤ X/10000
  size : A ≤ q
  nonempty : 0 < v
  lower : X ≤ 1200*(q:ℝ)*v
  upper : 1000*(q:ℝ)*v ≤ X

variable {D : Design} {X Z V : ℝ} {q A v N d J : ℕ} {L P Q : Line} {S : Finset ℕ}

lemma spare (H : Setup D X Z V q) : 10000*Z^2 ≤ X := by
  have hz := H.Z_pos
  calc
    _ ≤ 1000*Z*Z^2 := by nlinarith [mul_le_mul_of_nonneg_right H.margin.z (sq_nonneg Z)]
    _ = 1000*Z^3 := by ring
    _ ≤ 1000*Z^128 := mul_le_mul_of_nonneg_left (H.margin.pow_le (show 3 ≤ 128 by decide)) (by norm_num)
    _ ≤ X := H.height

lemma dimensions (H : Setup D X Z V q) (ha : A ≤ q) :
    Dimensions X A q (indexSize X q) := by
  have hx := H.X_pos
  have hq := H.qpos
  have hq' : (q:ℝ) ≤ X/10000 := by
    have hz := pow_le_pow_right₀ H.margin.Z1 (show 1 ≤ 2 by decide)
    rw [pow_one] at hz
    linarith [spare H,H.qle]
  have he := (div_lt_iff₀ (by positivity : 0 < 1000*(q:ℝ))).mp
    (Nat.lt_floor_add_one (X/(1000*q)))
  have hu := (le_div_iff₀ (by positivity : 0 < 1000*(q:ℝ))).mp
    (Nat.floor_le (by positivity : 0 ≤ X/(1000*q)))
  rw [indexSize]
  refine ⟨hx,hq,hq',ha,Nat.floor_pos.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith)),
    by linarith,by linarith⟩

namespace Dimensions
variable (h : Dimensions X A q v)
include h

lemma grid : X ≤ 40*(q:ℝ)*((32*v:ℕ):ℝ) := by
  push_cast
  nlinarith [h.lower,Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) v]

lemma min_size (H : Setup D X Z V q) : 2*Z ≤ ((32*v:ℕ):ℝ) := by
  have hx := h.grid
  have h₂ := mul_le_mul_of_nonneg_right H.qle (Nat.cast_nonneg (α:=ℝ) (32*v))
  apply le_of_mul_le_mul_left _ H.Z_pos
  linarith only [hx,h₂,spare H,sq_nonneg Z]

lemma residual (H : Setup D X Z V q) : X / Z^4 ≤ ((32*v:ℕ):ℝ) / Z := by
  have hz := H.Z_pos
  have he : 40 ≤ Z^2 := by nlinarith [H.margin.z]
  rw [div_le_div_iff₀ (by positivity) hz]
  apply (mul_le_mul_of_nonneg_right h.grid hz.le).trans
  calc
    _ ≤ Z^2 * Z * ((32*v:ℕ):ℝ) * Z := by gcongr; exact H.qle
    _ = _ := by ring

lemma long : Long X q 0 (8*v) := by
  have := h.mod_pos
  refine ⟨Nat.zero_le _,?_⟩
  rw [len,Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  nlinarith [h.lower,h.pos]

lemma domain (a : ℕ) (hl : 21*X/100 ≤ a) (hu : (a:ℝ) ≤ 3*X/4) :
    Domain X A v ⟨a,q,h.mod_pos⟩ := by
  have ha : (A:ℝ) ≤ q := by exact_mod_cast h.size
  refine ⟨h.nonempty,?_,?_,h.long⟩
  · change X/5 + 2*A ≤ (a:ℝ)
    linarith [h.small,h.pos]
  simp only [Line.val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith [h.small,h.upper,h.pos]

lemma align (a : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ y : ℕ, y ≡ a [MOD q] ∧ b-X/100 ≤ y ∧ (y:ℝ) ≤ b+X/100 := by
  let k := ⌊b⌋₊
  let z := minusMod q a k % q
  have he : (z:ℝ) < q := by exact_mod_cast Nat.mod_lt _ h.mod_pos
  have h₁ : (k:ℝ) ≤ b := Nat.floor_le hb
  have h₂ : b < (k:ℝ)+1 := Nat.lt_floor_add_one b
  have h₃ : 1 ≤ (q:ℝ) := by exact_mod_cast h.mod_pos
  refine ⟨k+z,round_to_class h.mod_pos _ _,?_⟩
  rw [Nat.cast_add]
  constructor <;> linarith [h.small,Nat.cast_nonneg (α:=ℝ) z]

theorem place_tracks (hn : Target X N) {a b c : ℕ} (he : a+b+c ≡ N [MOD q])
    (H₁ : Admitted .first A q J S a) (H₂ : Admitted .second A q J S b)
    (H₃ : Admitted .first A q J S c) (firstClass secondClass : ℕ → Prop)
    (ha : ∀ x, x ≡ a [MOD q] → firstClass x) (hb : ∀ y, y ≡ b [MOD q] → secondClass y) :
    ∃ a b c : ℕ, Admitted .first A q J S a ∧ Admitted .second A q J S b ∧
      Admitted .first A q J S c ∧ Tracks X N A v
        ⟨a,q,h.mod_pos⟩ ⟨b,q,h.mod_pos⟩ ⟨c,q,h.mod_pos⟩ firstClass secondClass := by
  have hx := h.pos
  obtain ⟨p,hp,hpl,hpu⟩ := h.align a (b:=22*X/100) (by positivity)
  obtain ⟨q',hq,hql,hqu⟩ := h.align b (b:=34*X/100) (by positivity)
  let r := N - (p+q'+q*(11*v))
  have hle : p+q'+q*(11*v) ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast; linarith [h.upper,hn.2.1]
  have hsum : p+q'+r+q*(11*v) = N := by unfold r; omega
  have hr : r ≡ c [MOD q] := by
    apply Nat.ModEq.add_left_cancel' (p+q')
    have ht : p+q'+r ≡ N [MOD q] := by
      exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right q (11*v))).symm.trans
        (congrArg (· % q) hsum)
    exact (ht.trans he.symm).trans (((hp.add hq).add_right c).symm)
  have hreal : (p:ℝ)+q'+r+q*(11*v) = N := by exact_mod_cast hsum
  have hl : 40*X/100 ≤ (r:ℝ) := by linarith [h.upper,hn.2.1]
  have hu : (r:ℝ) ≤ 3*X/4 := by linarith [hn.2.2,h.lower]
  have hs : (A:ℝ) ≤ q := by exact_mod_cast h.size
  refine ⟨p,q',r,H₁.move hp,H₂.move hq,H₃.move hr,hx,
    h.domain p (by linarith) (by linarith),h.domain q' (by linarith) (by linarith),
    h.domain r (by linarith) hu,?_,?_,?_,?_,?_⟩
  · exact fun i => ha _ ((Nat.add_modEq_left_iff.mpr (dvd_mul_right q i)).trans hp)
  · exact fun i => hb _ ((Nat.add_modEq_left_iff.mpr (dvd_mul_right q i)).trans hq)
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    simp only [Line.val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith [h.upper,h.small]
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    simp only [Line.val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith [h.upper,h.small]
  intro x y w hw
  simp only [Line.val]
  calc
    _ = p+q'+r+q*(x+y+w) := by ring
    _ = _ := by rw [hw,hsum]

theorem tracks (hn : Target X N) (hd : A ∣ q) (hc : Classes N A q J S) :
    ∃ a b c : ℕ, Admitted .first A q J S a ∧ Admitted .second A q J S b ∧
      Admitted .first A q J S c ∧ Tracks X N A v
        ⟨a,q,h.mod_pos⟩ ⟨b,q,h.mod_pos⟩ ⟨c,q,h.mod_pos⟩ := by
  obtain ⟨a,b,c,he,ha,hb,H₁,H₂,H₃⟩ := hc
  exact h.place_tracks hn he H₁ H₂ H₃ (fun x => x ≡ 1 [MOD A]) (Signs N A)
    (fun _ h => (h.of_dvd hd).trans ha) (fun _ h => hb.transfer (h.of_dvd hd))

end Dimensions
end
end Goldbach.Triple
