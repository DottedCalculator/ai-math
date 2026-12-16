import Goldbach.DivisorAverage

/-! # Prescribing a divisor of the two equal gaps

The dilation is allowed to contain any d up to a small multiple of H.
The estimate for the totient ratio is uniform in d.
-/
namespace Goldbach
open Finset Filter Dilates
noncomputable section

structure DivisibleLengths (X c K : ℝ) (d : ℕ) (G : Finset ℕ) : Prop where
  count : c * H X / d ≤ G.card
  even : ∀ g ∈ G, Even g
  scale : ∀ g ∈ G, c * H X ≤ g ∧ (g:ℝ) ≤ H X
  divides : ∀ g ∈ G, d ∣ g
  totient : ∀ g ∈ G, (g:ℝ)/g.totient ≤ K * ((d:ℝ)/d.totient)

def LengthFamily (X c K : ℝ) (d : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ G : Finset ℕ, DivisibleLengths X c K d G ∧ ∀ g ∈ G, P g

variable {X c τ δ : ℝ} {B d k : ℕ}

lemma dilation_window (hB : 0 < B) (hδ : δ = τ/(4*(B:ℝ)^2))
    (hd : 0 < d) (h : (d:ℝ) ≤ δ * H X) :
    ∃ n : ℕ, 0 < n ∧ δ * H X ≤ (d:ℝ)*n ∧
      ((B*(d*(2*n))*B:ℕ):ℝ) ≤ τ * H X := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  let v := 2*(δ * H X)/d
  have hv : 2 ≤ v := by unfold v; rw [le_div_iff₀ hd0]; linarith
  have hlo : δ * H X ≤ (d:ℝ)*⌊v⌋₊ := by
    have hl := Nat.lt_floor_add_one v
    have hx : v*(d:ℝ) = 2*(δ*H X) := div_mul_cancel₀ _ hd0.ne'
    linarith only [mul_le_mul_of_nonneg_right
      (show v/2 ≤ (⌊v⌋₊:ℝ) by linarith) hd0.le,hx]
  refine ⟨⌊v⌋₊,Nat.floor_pos.mpr (by linarith),hlo,?_⟩
  have he := (le_div_iff₀ hd0).mp
    (show (⌊v⌋₊:ℝ) ≤ 2*(δ*H X)/d from Nat.floor_le (by linarith : 0 ≤ v))
  have heq : 4*(B:ℝ)^2 * δ = τ := by rw [hδ]; field_simp
  push_cast
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (B:ℝ)),congrArg (· * H X) heq]

theorem select_dilations (hB : 0 < B) (hδ : δ = τ/(4*(B:ℝ)^2)) (hτ : τ ≤ 1)
    (hc : 0 < c) (hc' : c ≤ δ/(2*B)) (hh : 0 ≤ H X)
    (hd : 0 < d) (h : (d:ℝ) ≤ c*H X) (P : ℕ → Prop)
    (make : ∀ m : ℕ, 0 < m → δ*H X ≤ ((B*m:ℕ):ℝ) →
      ((B*m*B:ℕ):ℝ) ≤ τ*H X →
      ∃ g : ℕ, B*m ∣ g ∧ B*m ≤ g ∧ g ≤ B*m*B ∧ g ∣ B*m*B ∧ Even g ∧ P g) :
    LengthFamily X c (bound B) d P := by
  classical
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hcd : c * (2*B) ≤ δ := (le_div_iff₀ (by positivity)).mp hc'
  have hcl : c ≤ δ := by nlinarith
  obtain ⟨n,hn,hl,hu⟩ := dilation_window hB hδ hd
    (h.trans (mul_le_mul_of_nonneg_right hcl hh))
  let T := (keep n).image (d * ·)
  have makeT (m : ℕ) (hm : m ∈ T) :
      ∃ g : ℕ, 0 < m ∧ B*m ∣ g ∧ B*m ≤ g ∧ g ≤ B*m*B ∧
        Even g ∧ c*H X ≤ g ∧ (g:ℝ) ≤ H X ∧ d ∣ g ∧
        ratio g ≤ bound B * ratio d ∧ P g := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    obtain ⟨hjl,hju⟩ := mem_Icc.mp (mem_filter.mp hj).1
    have hm0 := Nat.mul_pos hd (hn.trans_le hjl)
    have hlow : δ * H X ≤ ((B*(d*j):ℕ):ℝ) := by
      rw [←Nat.cast_mul] at hl
      exact hl.trans (Nat.cast_le.mpr ((Nat.mul_le_mul_left d hjl).trans
        (Nat.le_mul_of_pos_left _ hB)))
    have hupp : ((B*(d*j)*B:ℕ):ℝ) ≤ τ*H X :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_right B (Nat.mul_le_mul_left B
        (Nat.mul_le_mul_left d hju)))).trans hu
    obtain ⟨g,hg,h₁,h₂,h₃,he,hp⟩ := make _ hm0 hlow hupp
    refine ⟨g,hm0,hg,h₁,h₂,he,?_,?_,?_,?_,hp⟩
    · exact (mul_le_mul_of_nonneg_right hcl hh).trans (hlow.trans (Nat.cast_le.mpr h₁))
    · exact (Nat.cast_le.mpr h₂).trans (hupp.trans (mul_le_of_le_one_left hh hτ))
    · exact (dvd_mul_of_dvd_right (dvd_mul_right d j) B).trans hg
    exact dilation_ratio hB hd hn hj ((Nat.mul_pos hB hm0).trans_le h₁) h₃
  choose! f hf using makeT
  have hcT : T.card ≤ (T.image f).card * B :=
    count_dilates hB T f fun m hm => by
      obtain ⟨hm',h₁,h₂,h₃,_⟩ := hf _ hm
      exact ⟨hm',h₁,h₂,h₃⟩
  have hnT : n ≤ 2 * T.card := by
    have he : T.card = (keep n).card := card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel hd)
    rw [he]; exact keep_many hn
  have hnum : c * H X / d ≤ ((T.image f).card:ℝ) := by
    rw [div_le_iff₀ hd']
    apply le_of_mul_le_mul_right _ (show 0 < 2*(B:ℝ) by positivity)
    have hi : (n:ℝ) ≤ 2*((T.image f).card:ℝ)*B := by
      have he := hnT.trans (Nat.mul_le_mul_left 2 hcT)
      rw [mul_assoc]
      exact_mod_cast he
    linarith only [mul_le_mul_of_nonneg_right hcd hh,hl,mul_le_mul_of_nonneg_left hi hd'.le]
  have hf' (g : ℕ) (hg : g ∈ T.image f) : Even g ∧ c*H X ≤ g ∧ (g:ℝ) ≤ H X ∧ d ∣ g ∧
      ratio g ≤ bound B * ratio d ∧ P g := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hg
    exact (hf _ hm).2.2.2.2
  exact ⟨_,⟨hnum,fun g h => (hf' g h).1,fun g h => ⟨(hf' g h).2.1,(hf' g h).2.2.1⟩,
    fun g h => (hf' g h).2.2.2.1,fun g h => (hf' g h).2.2.2.2.1⟩,
    fun g h => (hf' g h).2.2.2.2.2⟩

lemma select_frames (hτ : τ ≤ 1) (hB : 0 < B)
    (hdvd : ∀ p : ℕ, p.Prime → p ≤ cutoff k → p ∣ B)
    (gen : ∀ m : ℕ, 0 < m →
      ∃ S, S.card = cliqueSize k ∧ Frame S (B*m) (B*m*B))
    (hδ : δ = τ/(4*(B:ℝ)^2)) (hc : 0 < c) (hc' : c ≤ δ/(2*B))
    (hh : 0 ≤ H X) (hd : 0 < d) (h : (d:ℝ) ≤ c*H X)
    (P : ℕ → Prop) (make : ∀ (b D : ℕ) S, Admissible X τ δ k b D S →
      ∃ e ∈ edges S, P (width e)) : LengthFamily X c (bound B) d P := by
  apply select_dilations hB hδ hτ hc hc' hh hd h
  intro m hm hl hu
  obtain ⟨S,hS,F⟩ := gen m hm
  obtain ⟨e,he,hp⟩ := make _ _ S ⟨F,hS,hl,hu,
    fun p hp h => dvd_mul_of_dvd_left (hdvd _ hp h) _⟩
  exact ⟨_,F.dvd_width he,(F.scale he).1,(F.scale he).2,F.divides _ he,F.even he,hp⟩

def PrescribedDivisor : Prop :=
  ∃ (c K : ℝ) (M : ℝ → ℝ), 0 < c ∧ 0 < K ∧ NearLinear M ∧
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ c * H X →
      LengthFamily X c K d (fun g => ∀ N, Target X N →
        Representations X c (M X) N g (fun _ => True)) ∧
      (∀ N, Target X N → LengthFamily X c K d (fun g =>
        Representations X c (M X) N g (fun q => g ∣ q^2-1 ∧ Signs N g q)))

theorem divisors_from_rows (est : RowEstimates) : PrescribedDivisor := by
  obtain ⟨k,τ,_,hτ,hτ1,est⟩ := est
  obtain ⟨B,hB,hdvd,gen⟩ := frames (cliqueSize k) (cutoff k)
  let δ := τ / (4 * (B:ℝ)^2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨b,M,hb,hm,hest⟩ := est δ hδ
  let c := min b (δ / (2*B))
  have hc : 0 < c := lt_min hb (by positivity)
  refine ⟨c,bound B,M,hc,bound_pos hB,hm,?_⟩
  filter_upwards [hest,tendsto_H.eventually (eventually_ge_atTop 0),
    tendsto_H₀.eventually (eventually_ge_atTop 0),eventually_ge_atTop (2:ℝ),
    H_sublinear.bound (show (0:ℝ)<1/100 by norm_num)] with X rows hh hh₀ hx hsmall d hd h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hh,
    abs_of_nonneg (by linarith : 0 ≤ X)] at hsmall
  have hD {a D : ℕ} {S : Finset ℕ} (F : Admissible X τ δ k a D S) : (D:ℝ) ≤ X/100 :=
    F.upper.trans ((mul_le_of_le_one_left hh hτ1).trans (by linarith))
  have choose := select_frames hτ1 hB hdvd gen (show δ = _ from rfl) hc
    (min_le_right _ _) hh hd h
  constructor
  · apply choose
    intro a D S F
    obtain ⟨A⟩ := rows a D S F
    exact (A.weaken (min_le_left _ _) hh hh₀).before_target hx (hD F) F.toFrame F.count.ge
  intro N hN
  apply choose
  intro a D S F
  obtain ⟨A⟩ := rows a D S F
  exact (A.weaken (min_le_left _ _) hh hh₀).after_target hx (hD F) F.toFrame F.count.ge hN

end
end Goldbach
