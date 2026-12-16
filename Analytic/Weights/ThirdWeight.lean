import Analytic.Weights.ThirdMean

/-! # The signed third-prime weight on an arbitrary admissible progression -/
namespace Goldbach.Weights.Setup
open Finset Real _root_.Goldbach.Fourier
noncomputable section

variable {D : Design} {X Z V η R : ℝ} {Q : ℕ} {L : Line} {t : ℕ} (S : Setup D X Z V Q)
include S

lemma third_size (hq : L.Q = Q) (ha : L.A < Q)
    (ht : t ∈ Ioc (low X L.Q) (high X L.Q)) :
    X/5 ≤ (L.val t:ℝ) ∧ (L.val t:ℝ) ≤ 4*X/5 + X/1000 := by
  have hQ : (L.Q:ℝ) ≤ X/1000 := hq ▸ S.roomQ
  have hQ' : 0 < (L.Q:ℝ) := by exact_mod_cast L.pos
  have ha' : L.A < L.Q := by rwa [hq]
  have hb := (third_range S.X_pos ha' (by linarith [S.X_pos])).1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp ht
  refine ⟨hb.low.trans (Nat.cast_le.mpr (L.mono.monotone hl.le)),?_⟩
  have hX := S.X_pos
  have hv := (le_div_iff₀ hQ').mp ((Nat.cast_le.mpr hu).trans
    (Nat.floor_le (by positivity : 0 ≤ 4*X/5/L.Q)))
  rw [Line.val,Nat.cast_add,Nat.cast_mul]
  linarith [show (L.A:ℝ) < L.Q by exact_mod_cast ha']

lemma site_bounds (ht : X/5 ≤ (L.val t:ℝ) ∧ (L.val t:ℝ) ≤ 4*X/5 + X/1000)
    (hR : R ≤ H₀ X) (hr : 0 ≤ R) :
    Q + ⌊R⌋₊ < L.val t ∧ ∀ i ≤ 2*⌊R⌋₊, X/10 ≤ (site L ⌊R⌋₊ i t:ℝ) ∧
      (site L ⌊R⌋₊ i t:ℝ) ≤ X := by
  have hlu := (Nat.floor_le hr).trans (hR.trans (S.span₀.trans S.roomZ))
  have hb : Q + ⌊R⌋₊ < L.val t := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_add]
    linarith [S.roomQ,ht.1,S.X_pos]
  refine ⟨hb,?_⟩
  intro i hi
  have hi' : (i:ℝ) ≤ 2*(⌊R⌋₊:ℝ) := by exact_mod_cast hi
  rw [site,Nat.cast_sub (by omega : ⌊R⌋₊ ≤ L.val t + i),Nat.cast_add]
  constructor <;> linarith [S.X_pos,ht.1,ht.2,Nat.cast_nonneg (α:=ℝ) i]

lemma lower_cap {r : Flag → ℕ} (hq : L.Q = Q) (ha : L.A < Q)
    (hR : R ≤ H₀ X) (hr : 0 ≤ R) (hj : (neighbours L ⌊R⌋₊).card ≤ D.h)
    (root : RootData D.P L ⌊R⌋₊ r)
    (ht : t ∈ Ioc (low X L.Q) (high X L.Q)) :
    D.lowerWeight L.Q ∅ (neighbours L ⌊R⌋₊) r t * theta (L.val t) ≤ V := by
  let J := neighbours L ⌊R⌋₊
  obtain ⟨hb,hs⟩ := S.site_bounds (S.third_size hq ha ht) hR hr
  have hd : Disjoint (∅ : Finset ℕ) J := (disjoint_empty_left _)
  have hits : Hits D.B J r t D.x := by
    rw [S.logX]
    apply root.hits (by omega) _ D.env.sub
    intro i hi
    have h := hs i (outside hi).2
    exact ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by linarith [S.X_pos]) h.1),h.2⟩
  have hmain := S.cap (r:=r) (n:=t) hd (by simp) hj (by simp [Hits]) hits
  have hn := D.normal_ge ∅ J
  have hm := D.normal_pos ∅ J
  have hθ : theta (L.val t) ≤ D.x := by
    have ht' := S.third_size hq ha ht
    unfold theta
    split
    · rw [S.logX]
      exact log_le_log (by linarith [ht'.1,S.X_pos]) (by linarith [ht'.2,S.X_pos])
    exact S.x_pos.le
  have hsc : density L.Q * (8/D.normal ∅ J) ≤ 8 :=
    (mul_le_of_le_one_left (by positivity) (density_le L.pos)).trans
      (div_le_self (by norm_num) hn)
  have hnn := density_pos L.pos
  have hu : D.lowerWeight L.Q ∅ J r t ≤ 8 * exp (capLog D.k D.x) :=
    (mul_le_mul_of_nonneg_left (D.raw_le ∅ J r t) (by positivity :
      0 ≤ density L.Q * (8/D.normal ∅ J))).trans
        (mul_le_mul hsc hmain (D.weight_nn ..) (by norm_num))
  exact (mul_le_mul hu hθ (theta_nonneg _) (by positivity)).trans
    (by linarith only [S.room_cap])

lemma away {r : Flag → ℕ} (hq : L.Q = Q) (ha : L.A < Q) (hR : R ≤ H₀ X) (hr : 0 ≤ R)
    (root : RootData D.P L ⌊R⌋₊ r) (ht : t ∈ Ioc (low X L.Q) (high X L.Q))
    (hw : 0 < D.lowerWeight L.Q ∅ (neighbours L ⌊R⌋₊) r t) :
    Isolated (L.val t) R := by
  obtain ⟨hb,hs⟩ := S.site_bounds (S.third_size hq ha ht) hR hr
  have hm := D.normal_pos ∅ (neighbours L ⌊R⌋₊)
  have hp := density_pos L.pos
  have hraw := pos_of_mul_pos_right hw (by positivity :
    0 ≤ density L.Q * (8 / D.normal ∅ (neighbours L ⌊R⌋₊)))
  apply isolated_of_neighbours hr (by omega) (by rwa [hq])
  intro i hi hprime
  apply D.raw_pos (disjoint_empty_left _) hraw i hi
  apply root.prime_miss D.env.primes D.env.sub (by omega) _ hprime
  intro p h
  exact (Nat.cast_lt (α:=ℝ)).mp ((S.prime_limit _ h).trans_le (hs _ (outside hi).2).1)

theorem third (hη : 0 < η) (ht : Tolerable D.x η) :
    ThirdWeights X Z V η Q D.h := by
  intro L hq ha hl R hr hR hf
  rw [← hq] at hl
  let J := neighbours L ⌊R⌋₊
  have hj : J.card ≤ D.h := by
    apply (card_le_card (erase_subset ..)).trans
    unfold sites
    rw [hq]
    exact hf _
  have hs : ∀ p ∈ D.B, 2*⌊R⌋₊ < p := by
    intro p hp
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    linarith [Nat.floor_le hr,S.extra_h₀ p hp]
  obtain ⟨r,root⟩ := roots_exist (L:=L) D.env.primes (by rw [hq]; exact S.noQ) ⌊R⌋₊
  have hw : D.Works ∅ J r (.prime L hl) := third_ready root hl hj hs
  have hi : (∅:Finset ℕ).card ≤ D.k := by simp
  obtain ⟨W,hW,hc,hm⟩ := D.lower_expansion L.Q L.pos hi hj r
  have hs' : CompatiblePeriod W (period D.P) := fun _ hi => (hm _ hi).1
  refine ⟨W,⟨⟨hc.trans S.cost,?_⟩,D.lower_main (disjoint_empty_left _) hi hj hl hw S.huge hs' hW,
    S.cheap_lower (disjoint_empty_left _) hi hj hη ht hq hl hw hs' hW,?_,?_⟩⟩
  · intro i h
    rw [Nat.cast_mul,hq]
    exact (mul_le_mul_of_nonneg_left (hm i h).2 (Nat.cast_nonneg Q)).trans S.moduli
  · intro t ht'
    rw [hW]
    exact S.lower_cap hq ha hR hr hj root ht'
  intro t ht' h _
  rw [hW] at h
  exact S.away hq ha hR hr root ht' h

end
end Goldbach.Weights.Setup
