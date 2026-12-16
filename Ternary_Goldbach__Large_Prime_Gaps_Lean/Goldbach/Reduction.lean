import Goldbach.Counting

/-! # From single-row information and mixing to both clauses of Theorem 1 -/

namespace Goldbach
open Filter Finset Asymptotics

/-- Number of residue exclusions to budget for at small primes. -/
def cutoff (k : ℕ) := cliqueSize k + k + k^2 + 4

/-- A frame, with constants fixed before X tends to infinity. -/
structure Admissible (X τ δ : ℝ) (k d D : ℕ) (S : Finset ℕ) : Prop extends Frame S d D where
  count : S.card = cliqueSize k
  lower : δ * H X ≤ d
  upper : (D : ℝ) ≤ τ * H X
  contains : ∀ p : ℕ, p.Prime → p ≤ cutoff k → p ∣ d

/-- Intermediate row statement, specialized to pairs. The weighted
version and its hypotheses are in separate modules. -/
def RowEstimates : Prop :=
  ∃ (k : ℕ) (τ : ℝ), 2 ≤ k ∧ 0 < τ ∧ τ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ (c : ℝ) (M : ℝ → ℝ), 0 < c ∧ NearLinear M ∧
      ∀ᶠ X : ℝ in atTop, ∀ (d D : ℕ) (S : Finset ℕ), Admissible X τ δ k d D S →
        Nonempty (Rows X c (M X) k D S)

def Rows.weaken {X c b M : ℝ} {k D : ℕ} {S : Finset ℕ}
    (A : Rows X c M k D S) (hb : b ≤ c) (hh : 0 ≤ H X) (hh₀ : 0 ≤ H₀ X) :
    Rows X b M k D S where
  left := A.left
  right := A.right
  first := A.first
  second := A.second
  mix := by
    intro e he N z hn hz hl hr
    have hle := mul_le_mul_of_nonneg_right hb hh
    have hle' := mul_le_mul_of_nonneg_right hb hh₀
    refine (A.mix e he N z hn hz hl hr).mono ?_
    rintro x ⟨l,hx⟩
    refine ⟨⟨l.band,l.residue,l.pair.mono hle⟩,hx.mono ?_⟩
    rintro y ⟨r,t⟩
    exact ⟨⟨r.band,r.residue,r.pair.mono hle⟩,t.prime,t.isolated.mono hle'⟩

theorem of_row_estimates (est : RowEstimates) : Theorem1i ∧ Theorem1ii := by
  obtain ⟨k,τ,_,hτ,hτ1,est⟩ := est
  obtain ⟨B,hB,hdvd,gen⟩ := frames (cliqueSize k) (cutoff k)
  let δ := τ / (4 * (B:ℝ)^2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨b,M,hb,hm,hest⟩ := est δ hδ
  let c := min b (δ / B)
  have hc : 0 < c := lt_min hb (by positivity)
  have both : ∀ᶠ X : ℝ in atTop,
      (∃ G, Lengths X c 1 G ∧ ∀ g ∈ G, ∀ N, Target X N →
        Representations X c (M X) N g (fun _ => True)) ∧
      (∀ N, Target X N → ∃ G, Lengths X c 1 G ∧ ∀ g ∈ G,
        Representations X c (M X) N g (fun q => g ∣ q^2-1 ∧ Signs N g q)) := by
    filter_upwards [hest, dilations hB hτ (show c ≤ δ / B from min_le_right _ _),
      tendsto_H.eventually (eventually_ge_atTop 0),tendsto_H₀.eventually (eventually_ge_atTop 0),
      eventually_ge_atTop (2:ℝ), H_sublinear.bound (show (0:ℝ)<1/100 by norm_num)]
      with X rows hdil hh hh₀ hx hsmall
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh, abs_of_nonneg (by linarith : 0 ≤ X)]
      at hsmall
    obtain ⟨n,hn⟩ := hdil
    have make : ∀ j ∈ Icc n (2*n), ∃ S, S.card = cliqueSize k ∧
        Frame S (B*j) (B*j*B) ∧ ((B*j*B:ℕ):ℝ) ≤ X/100 ∧
        Nonempty (Rows X c (M X) k (B*j*B) S) := by
      intro j hj
      obtain ⟨hjl,hju⟩ := mem_Icc.mp hj
      obtain ⟨S,hS,F⟩ := gen j (hn.large.trans_le hjl)
      have hu : ((B*j*B:ℕ):ℝ) ≤ τ * H X :=
        le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B hju))) hn.upper
      have hl : δ * H X ≤ ((B*j:ℕ):ℝ) := by
        rw [show δ * H X = τ * H X / (4*(B:ℝ)^2) from by unfold δ; ring]
        exact hn.lower.trans (Nat.cast_le.mpr (hjl.trans (Nat.le_mul_of_pos_left _ hB)))
      obtain ⟨A⟩ := rows _ _ S ⟨F,hS,hl,hu,
        fun p hp h => dvd_mul_of_dvd_left (hdvd _ hp h) _⟩
      exact ⟨S,hS,F,hu.trans ((mul_le_of_le_one_left hh hτ1).trans (by linarith)),
        ⟨A.weaken (min_le_left _ _) hh hh₀⟩⟩
    constructor
    · apply count_lengths hB hh hτ1 hc hn
      intro j hj
      obtain ⟨S,hS,F,hD,⟨A⟩⟩ := make j hj
      obtain ⟨e,he,w⟩ := A.before_target hx hD F hS.ge
      exact ⟨width e,F.dvd_width he,(F.scale he).1,(F.scale he).2,F.even he,w⟩
    · intro N hN
      apply count_lengths hB hh hτ1 hc hn
      intro j hj
      obtain ⟨S,hS,F,hD,⟨A⟩⟩ := make j hj
      obtain ⟨e,he,w⟩ := A.after_target hx hD F hS.ge hN
      exact ⟨width e,F.dvd_width he,(F.scale he).1,(F.scale he).2,F.even he,w⟩
  exact ⟨⟨c,1,M,hc,zero_lt_one,hm,both.mono fun _ h => h.1⟩,
    ⟨c,1,M,hc,zero_lt_one,hm,both.mono fun _ h => h.2⟩⟩

end Goldbach
