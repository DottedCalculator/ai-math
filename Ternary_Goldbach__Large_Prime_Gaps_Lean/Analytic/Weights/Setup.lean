import Analytic.Weights.Estimates
import Analytic.Reduction
import Goldbach.Weights.Sites

/-! # Common scale conditions for the three progressions -/
namespace Goldbach.Weights
open Finset Real _root_.Goldbach.Fourier
noncomputable section

def totRatio (Q : ℕ) : ℝ := (Q:ℝ) / Q.totient

lemma totRatio_ge {Q : ℕ} (hq : 0 < Q) : 1 ≤ totRatio Q := by
  have ht := Nat.totient_pos.mpr hq
  rw [totRatio,one_le_div (by positivity)]
  exact_mod_cast Nat.totient_le Q

/-- Sizes are intentionally loose. Z is X^(1/16384); x is log X. -/
structure Setup (D : Design) (X Z V : ℝ) (Q : ℕ) : Prop where
  margin : Margins X Z
  qpos : 0 < Q
  qle : (Q:ℝ) ≤ Z
  logX : D.x = Real.log X
  huge : 1000 ≤ D.x
  logx : 10 ≤ log D.x
  kpos : 2 ≤ D.k
  kle : (D.k:ℝ) ≤ D.x
  span : H X ≤ Z
  span₀ : H₀ X ≤ Z
  b : D.b = log D.x ^ 2
  R : D.R ≤ D.x
  moduli : Q * D.modLimit ≤ Z
  cost : 8 * (1+D.x) * D.sumLimit ≤ Z
  noQ : ∀ p ∈ D.P, ¬p ∣ Q
  small : ∀ p ∈ D.P, (p:ℝ) ≤ Z^32
  large : ∀ p ∈ D.P, log D.x / 2 ≤ log p
  all : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Z^32 → p ∈ D.P ∨ p ∣ Q
  extra : ∀ p ∈ D.B, 4 * max (H X) (H₀ X) < (p:ℝ)
  harmonic : ∑ p ∈ D.P, v p ≤ 8*D.x/log D.x
  room : 10000 * (Q:ℝ) * D.x * exp (capLog D.k D.x) ≤ V
  push : 1000 * D.x ≤ (D.k:ℝ) * (totRatio Q * (gain D.P D.a ^ 2 / mass D.P D.a))

namespace Setup
variable {D : Design} {X Z V : ℝ} {Q : ℕ} (S : Setup D X Z V Q)
include S

lemma x_pos : 0 < D.x := by linarith [S.huge]
lemma x_le : D.x ≤ Z := S.logX.trans_le S.margin.log_le
lemma Z_pos : 0 < Z := S.margin.Zpos
lemma X_pos : 0 < X := S.margin.Xpos
lemma hq : 1 ≤ (Q:ℝ) := by exact_mod_cast S.qpos

lemma room_cap : 8 * D.x * exp (capLog D.k D.x) ≤ V := by
  have hx := S.x_pos
  exact le_trans (by gcongr; nlinarith [S.hq] :
    8 * D.x * exp (capLog D.k D.x) ≤ 10000 * (Q:ℝ) * D.x * exp (capLog D.k D.x)) S.room

omit S in
lemma mod_pos : 0 < D.modLimit := exp_pos _
omit S in
lemma cost_pos : 0 < D.sumLimit := exp_pos _

lemma mod_le : D.modLimit ≤ Z :=
  (le_mul_of_one_le_left (mod_pos (D:=D)).le S.hq).trans S.moduli

lemma cost_le : D.sumLimit ≤ Z :=
  (le_mul_of_one_le_left (cost_pos (D:=D)).le (by linarith [S.huge] : 1 ≤ 8*(1+D.x))).trans S.cost

lemma height : 1000 * Z^128 ≤ X := by
  have hz := S.margin.z
  have h : 1000 ≤ Z^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Z^128)).trans
    (by rw [←pow_add]; exact S.margin.pow_le_X (by decide))

lemma roomZ : Z ≤ X / 1000 := by
  have h := S.margin.pow_le (show 1 ≤ 128 by decide)
  rw [pow_one] at h
  linarith [S.height]

lemma roomQ : (Q:ℝ) ≤ X / 1000 := S.qle.trans S.roomZ

lemma prime_limit (p : ℕ) (hp : p ∈ D.P) : (p:ℝ) < X / 10 := by
  linarith [(S.small p hp).trans (S.margin.pow_le (show 32 ≤ 128 by decide)),
    S.height,S.X_pos]

lemma extra_h (p : ℕ) (hp : p ∈ D.B) : 4*H X < (p:ℝ) := by
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 4)).trans_lt
    (S.extra p hp)

lemma extra_h₀ (p : ℕ) (hp : p ∈ D.B) : 4*H₀ X < (p:ℝ) := by
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 4)).trans_lt
    (S.extra p hp)

lemma cap {I J : Finset ℕ} {r : Flag → ℕ} {n : ℕ} (hd : Disjoint I J)
    (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (ha : Hits D.P I r n D.x) (hb : Hits D.B J r n D.x) :
    D.weight I J r n ≤ exp (capLog D.k D.x) :=
  D.cap hd hi hj ha hb S.large S.logx S.harmonic S.b S.R

lemma supported {s : ℚ} (hs : (s.den:ℝ) ≤ Z^32) {L : Line} (hl : L.A.Coprime L.Q)
    (hq : L.Q = Q) : Supported (.prime L hl) D.P s := by
  apply accepts_den hl
  intro p hp hd
  have hle := (Nat.cast_le.mpr (Nat.le_of_dvd s.den_pos hd)).trans hs
  exact (S.all p hp hle).imp (fun h => dvd_per h) (by rw [hq]; exact id)

end Setup
end
end Goldbach.Weights
