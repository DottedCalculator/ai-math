import Analytic.Triple.Decay
import Analytic.Triple.Normalize

/-! # Complete means at the prime coordinates -/
namespace Goldbach.Triple
open Filter Finset Real Weights _root_.Goldbach.Fourier OAI.Problem337.MinorArc
noncomputable section

def Quiet (x δ : ℝ) := 10*(√x)^(-(4/5:ℝ)) ≤ δ

lemma quiet_eventually {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x : ℝ in atTop, Quiet x δ := by
  have h : Tendsto (fun x : ℝ => (√x)^(-(4/5:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 4/5 by norm_num)).comp tendsto_sqrt_atTop
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < δ/10 by positivity))] with x hx
  unfold Quiet
  linarith

variable {X Z V δ : ℝ} {D : Design} {Q i : ℕ} {I J : Finset ℕ} {s : ℚ}
  {r : Flag → ℕ} {w : Law} {L : Line}

lemma small_twist (H : Setup D X Z V Q) (ht : Quiet D.x δ)
    (hs : s ∈ centers Z) (hne : s ≠ 0) (hd : s.den ∣ period D.P) :
    10*(s.den:ℝ)^(-(4/5:ℝ)) ≤ δ := by
  have h1 : s.den ≠ 1 := by
    intro h
    have h' := (mem_normalizedCenters.mp hs).1
    have hp : 0 ≤ s.num := Rat.num_nonneg.mpr h'.1
    have he : (s.num:ℚ) = s := by simpa [h] using s.num_div_den
    have hl : s.num < 1 := by exact_mod_cast he.trans_lt h'.2
    exact hne (by rw [←he,show s.num=0 by omega]; simp)
  obtain ⟨p,hp,h₁⟩ := Nat.exists_prime_and_dvd h1
  have hle := (H.prime_sqrt p ((D.env.primes.mem hp).mpr (h₁.trans hd))).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd s.den_pos h₁))
  exact (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (sqrt_pos.mpr H.x_pos) hle (by norm_num : -(4/5:ℝ) ≤ 0))
    (by norm_num : (0:ℝ) ≤ 10)).trans ht

lemma scaled_decay {a b y : ℝ} (h : a/5 ≤ b) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hd : 10*y ≤ δ) : 2*a*y ≤ δ*b := by
  linarith only [mul_le_mul_of_nonneg_right h hy,mul_le_mul_of_nonneg_right hd hb]

lemma ordinary_small (H : Setup D X Z V Q) (ht : Quiet D.x δ)
    (hδ : 0 ≤ δ) (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (hw : D.Works I J r .ordinary) (s : ℚ) (hs : s ∈ centers Z) (hne : s ≠ 0) :
    ‖complete .ordinary (period D.P) (D.weight I J r) s‖ ≤
      δ * realMean .ordinary (period D.P) (D.weight I J r) := by
  have hlo := (D.weight_mean hd hi hj hw).1
  have hb := (div_pos (D.normal_pos I J) (by norm_num)).le.trans hlo
  by_cases h : s.den ∣ period D.P
  · exact (D.weight_decay hd hi hj hw s (fun _ _ => trivial)).trans
      (scaled_decay hlo hb (by positivity) (small_twist H ht hs hne h))
  rw [complete_vanish (w:=.ordinary) (f:=D.weight I J r) h (fun _ _ => square_periodic (D.fits hi hj).cols _ _)
    (fun _ _ => trivial),norm_zero]
  exact mul_nonneg hδ hb

lemma detect_eq (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (h : i ∈ I) (hm : ∀ n ∈ w.region (period D.P), Miss D.P r i n) (hs : s.den ∣ period D.P) :
    complete w (period D.P) (D.weight I J r) s =
      complete w (period D.P) (D.detect I J r i) s := by
  have he := (card_le_card (erase_subset i I)).trans hi
  rw [complete_of_dvd (f:=D.weight I J r) D.env.primes.pos (fun _ _ => square_periodic (D.fits hi hj).cols _ _) hs,
    complete_of_dvd (f:=D.detect I J r i) D.env.primes.pos (fun _ _ => square_periodic (D.fits he hj).cols _ _) hs,
    Law.mean,Law.mean]
  congr 1
  exact sum_congr rfl (fun n hn => by rw [D.at_prime hd h (hm _ hn)])

lemma prime_small (H : Setup D X Z V Q) (ht : Quiet D.x δ)
    (hδ : 0 ≤ δ) (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (h : i ∈ I) (hw : D.Works (I.erase i) J r w)
    (hm : ∀ n ∈ w.region (period D.P), Miss D.P r i n)
    (s : ℚ) (hs : s ∈ centers Z) (hne : s ≠ 0) (hc : Supported w D.P s) :
    ‖complete w (period D.P) (D.weight I J r) s‖ ≤
      δ * realMean w (period D.P) (D.weight I J r) := by
  have hlo := D.prime_mean hd hi hj h hw hm
  have hm' := D.good.norm_pos
  rw [D.normal_factor h J,←mul_div_assoc,show
    D.normal (I.erase i) J * mass D.P D.a * gain D.P D.a ^ 2 / mass D.P D.a =
    D.normal (I.erase i) J * gain D.P D.a ^ 2 by field_simp] at hlo
  have hn := D.normal_pos (I.erase i) J
  have hb := (show 0 ≤ D.normal (I.erase i) J * gain D.P D.a ^ 2/5 by positivity).trans hlo
  by_cases h' : s.den ∣ period D.P
  · rw [detect_eq hd hi hj h hm h']
    have hfit := D.fits ((card_le_card (erase_subset i I)).trans hi) hj
    exact (D.decay hw hfit (D.prime_bounds (hd.mono_left (erase_subset i I))) s hc).trans
      (scaled_decay hlo hb (by positivity) (small_twist H ht hs hne h'))
  rw [complete_vanish (f:=D.weight I J r) h' (fun _ _ => square_periodic (D.fits hi hj).cols _ _) hc,norm_zero]
  exact mul_nonneg hδ hb

lemma prime_coefficient (H : Setup D X Z V Q) (ht : Quiet D.x δ)
    (hδ : 0 ≤ δ) (hd : Disjoint I J) (hi : I.card ≤ D.k) (hj : J.card ≤ D.h)
    (h : i ∈ I) (hL : L.A.Coprime L.Q) (hq : L.Q = Q)
    (hw : D.Works (I.erase i) J r (.prime L hL))
    (hm : ∀ n ∈ (Law.prime L hL).region (period D.P), Miss D.P r i n)
    {W : SievePoly} (hW : CompatiblePeriod W (period D.P)) (he : W.eval = D.weight I J r)
    (s : ℚ) (hs : s ∈ centers Z) (hne : s ≠ 0) :
    ‖Fourier.coeff L W s‖ ≤ δ * W.main L := by
  have ha := prime_small H ht hδ hd hi hj h hw hm s hs hne
    (H.supported ((den_le hs).trans (H.margin.pow_le (by decide))) hL hq)
  have hh := complete_poly hL D.env.primes.pos hW s
  rw [he] at hh
  have hq0 := L.pos
  have hp := Nat.totient_pos.mpr L.pos
  rw [hh,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast] at ha
  rw [main_real hL D.env.primes.pos hW,he]
  apply le_of_mul_le_mul_left _ (show 0 < (L.Q.totient:ℝ)/L.Q by positivity)
  exact ha.trans_eq (by field_simp)

end
end Goldbach.Triple
