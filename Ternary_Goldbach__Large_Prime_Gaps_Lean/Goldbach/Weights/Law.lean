import Goldbach.Weights.Column
import Goldbach.Polynomial
import Mathlib.Data.Nat.Totient

/-!
# Complete averages in a progression

The ordinary law samples every index, while the prime law for A + Qn
samples those indices coprime to the modulus after the affine map.
Lifting a periodic function does not alter its average. The proof allows
the lifting factor and the existing period to share primes.
-/

namespace Goldbach.Weights
open Finset
noncomputable section

variable {m n p : ℕ}

lemma blocks {E : Type*} [AddCommMonoid E] (f : ℕ → E) (m n : ℕ) :
    ∑ t ∈ range (m*n), f t = ∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,←ih,← sum_range_add_sum_Ico f (Nat.le_add_right (m*n) m),
      sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simp only [add_comm (m*n)]

lemma permute_affine {E : Type*} [AddCommMonoid E] (f : ℕ → E) (a : ℕ)
    (hp : 0 < p) (hm : p.Coprime m) :
    ∑ i ∈ range p, f ((a + m*i)%p) = ∑ i ∈ range p, f i := by
  let g := fun i => (a+m*i)%p
  have hmap : Set.MapsTo g (range p) (range p) := fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  have hinj : Set.InjOn g (range p) := by
    intro i hi j hj h
    have he : a+m*i ≡ a+m*j [MOD p] := h
    exact ((Nat.ModEq.add_left_cancel' a he).cancel_left_of_coprime hm).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have surj := Finset.surjOn_of_injOn_of_card_le g hmap hinj le_rfl
  apply sum_bij (fun i _ => g i)
  · exact fun _ hi => hmap hi
  · exact fun _ hi _ hj => hinj hi hj
  · intro y hy; obtain ⟨x,hx,he⟩ := surj hy; exact ⟨x,hx,he⟩
  · exact fun _ _ => rfl

lemma unique_root (L : Line) (hp : 0 < p) (hc : p.Coprime L.Q) :
    ∃ a < p, ∀ i : ℕ, p ∣ L.val i ↔ i ≡ a [MOD p] := by
  let g := fun i => L.val i % p
  have hmap : Set.MapsTo g (range p) (range p) := fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  have hiff (i j : ℕ) : g i = g j ↔ i ≡ j [MOD p] :=
    ⟨fun h => (Nat.ModEq.add_left_cancel' L.A h).cancel_left_of_coprime hc,
      fun h => (h.mul_left L.Q).add_left L.A⟩
  have hinj : Set.InjOn g (range p) := fun i hi j hj h =>
    ((hiff i j).mp h).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  obtain ⟨a,ha,hzero⟩ := Finset.surjOn_of_injOn_of_card_le g hmap hinj le_rfl (mem_range.mpr hp)
  refine ⟨a,mem_range.mp ha,fun i => ?_⟩
  rw [←hiff,hzero]
  exact Nat.dvd_iff_mod_eq_zero

inductive Law
  | ordinary
  | prime (L : Line) (unit : L.A.Coprime L.Q)

namespace Law

def accepts : Law → ℕ → ℕ → Prop
  | .ordinary,_,_ => True
  | .prime L _,m,i => m.Coprime (L.val i)

instance (w : Law) (m i : ℕ) : Decidable (w.accepts m i) := by
  cases w <;> simp only [accepts] <;> infer_instance

def region (w : Law) (m : ℕ) := (range m).filter (w.accepts m)

def mean (w : Law) (m : ℕ) (f : ℕ → ℂ) :=
  (∑ t ∈ w.region m, f t) / (w.region m).card

lemma accepts_congr (w : Law) {i j : ℕ} (h : i ≡ j [MOD m]) :
    w.accepts m i ↔ w.accepts m j := by
  cases w with
  | ordinary => rfl
  | prime L _ =>
    have he : L.val i ≡ L.val j [MOD m] := (h.mul_left L.Q).add_left _
    simp only [accepts,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm m,he.gcd_eq]

lemma accepts_mul (w : Law) (m n i : ℕ) :
    w.accepts (m*n) i ↔ w.accepts m i ∧ w.accepts n i := by
  cases w <;> simp [accepts,Nat.coprime_mul_iff_left]

lemma region_prime (L : Line) (hL : L.A.Coprime L.Q) (hp : p.Prime)
    (h : ¬ p ∣ L.Q) : ∃ a < p, (prime L hL).region p = (range p).erase a := by
  obtain ⟨a,ha,hroot⟩ := unique_root L hp.pos (hp.coprime_iff_not_dvd.mpr h)
  refine ⟨a,ha,?_⟩
  ext i
  simp only [region,mem_filter,mem_range,accepts,mem_erase,hp.coprime_iff_not_dvd,hroot]
  by_cases hi : i < p
  · have hiff : i ≡ a [MOD p] ↔ i = a :=
      ⟨fun he => he.eq_of_lt_of_lt hi ha, by rintro rfl; rfl⟩
    simp [hiff,hi]
  simp [hi]

lemma region_full (L : Line) (hL : L.A.Coprime L.Q) (hd : p ∣ L.Q) :
    (prime L hL).region p = range p := by
  apply filter_true_of_mem
  intro i _
  have he : L.val i ≡ L.A [MOD p] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hd _)
  exact Nat.Coprime.symm (he.gcd_eq.trans (hL.of_dvd_right hd))

lemma ordinary_region (m : ℕ) : ordinary.region m = range m := by simp [region,accepts]

lemma region_prime_card (w : Law) (hp : p.Prime) :
    (w.region p).card = p ∨ (w.region p).card = p-1 := by
  cases w with
  | ordinary => left; simp [ordinary_region]
  | prime L hL =>
    by_cases hd : p ∣ L.Q
    · left; rw [region_full _ _ hd,card_range]
    obtain ⟨a,ha,he⟩ := region_prime L hL hp hd
    right; rw [he,card_erase_of_mem (mem_range.mpr ha),card_range]

lemma region_one (w : Law) : w.region 1 = {0} := by cases w <;> simp [region,accepts]

lemma region_mass (w : Law) (n : ℕ) : ∑ _i ∈ w.region n, (1:ℂ) = (w.region n).card := by
  simp

lemma product_sum (w : Law) (hmn : n.Coprime m) (hn : 0 < n)
    (f g : ℕ → ℂ) (hf : ∀ a b, a ≡ b [MOD m] → f a = f b)
    (hg : ∀ a b, a ≡ b [MOD n] → g a = g b) :
    ∑ t ∈ w.region (m*n), f t * g t =
      (∑ t ∈ w.region m, f t) * ∑ t ∈ w.region n, g t := by
  simp only [region,sum_filter]
  rw [blocks,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← permute_affine (fun j => if w.accepts n j then g j else 0) i hn hmn, mul_sum]
  apply sum_congr rfl
  intro j _
  have he : i + m*j ≡ i [MOD m] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have he' := Nat.mod_modEq (i+m*j) n
  simp only [w.accepts_mul,w.accepts_congr he,w.accepts_congr he',hf _ _ he,hg _ _ he']
  split_ifs <;> simp_all

lemma region_mul (w : Law) (hmn : n.Coprime m) (hn : 0 < n) :
    (w.region (m*n)).card = (w.region m).card * (w.region n).card := by
  have h := w.product_sum hmn hn (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  simp only [mul_one,w.region_mass] at h
  exact_mod_cast h

lemma product_mean (w : Law) (hmn : n.Coprime m) (hn : 0 < n)
    (f g : ℕ → ℂ) (hf : ∀ a b, a ≡ b [MOD m] → f a = f b)
    (hg : ∀ a b, a ≡ b [MOD n] → g a = g b) :
    w.mean (m*n) (fun t => f t * g t) = w.mean m f * w.mean n g := by
  rw [mean,product_sum w hmn hn f g hf hg,region_mul w hmn hn,mean,mean,
    Nat.cast_mul,div_mul_div_comm]

end Law
end
end Goldbach.Weights
