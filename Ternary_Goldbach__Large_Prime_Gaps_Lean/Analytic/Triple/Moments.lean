import Analytic.Triple.Measure

/-! # Local first moment and probability of an extra prime -/
namespace Goldbach.Triple
open Finset Real Weights _root_.Goldbach.Fourier
noncomputable section

variable {D : Design} {X Z V δ U R : ℝ} {v d A x i : ℕ} {B S T : Finset ℕ}
  {σ : Side} {L : Line}

lemma ratio_large (H : Setup D X Z V L.Q) : 1000 ≤ Row.ratio D L.Q := by
  have hk : 0 < (D.k:ℝ) := by exact_mod_cast (show 0 < D.k by have := H.kpos; omega)
  apply le_of_mul_le_mul_left _ hk
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left H.kle (by norm_num : (0:ℝ) ≤ 1000)).trans H.push

lemma smooth_bound (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hx : x ∈ Icc (2*v) (6*v))
    {f : Signal} (hn : ∀ t, 0 ≤ f t) :
    smooth (32*v) B f x ≤ (∑ t ∈ Ioc 0 (8*v), f t)/B.card := by
  have hv : 0 < v := by
    obtain ⟨a,ha⟩ := card_pos.mp hb
    exact (mem_Icc.mp (hB ha)).1.trans (mem_Icc.mp (hB ha)).2
  have h (a : ℕ) (ha : a ∈ B) : (∑ b ∈ B, f (turn (32*v) a b x)) ≤ ∑ t ∈ Ioc 0 (8*v), f t := by
    have hinj : Set.InjOn (fun b => turn (32*v) a b x) B := by
      intro b h₁ c h₂ he
      have ha' : a < 32*v := by have := (mem_Icc.mp (hB ha)).2; omega
      change turn (32*v) a b x = turn (32*v) a c x at he
      have ht := turn_eq ha' b x
      rw [he] at ht
      have hmod := Nat.ModEq.add_left_cancel' x (ht.symm.trans (turn_eq ha' c x))
      exact hmod.eq_of_lt_of_lt (by have := (mem_Icc.mp (hB h₁)).2; omega)
        (by have := (mem_Icc.mp (hB h₂)).2; omega)
    rw [←sum_image hinj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => hn t)
    intro t ht
    obtain ⟨b,h',rfl⟩ := mem_image.mp ht
    exact turn_inside (hB ha) (hB h') hx
  apply (div_le_div_of_nonneg_right (sum_le_sum h) (sq_nonneg (B.card:ℝ))).trans_eq
  rw [sum_const,nsmul_eq_mul]
  field_simp

namespace Choice
variable (W : Choice D X Z V d A v S T σ L)

def primeSignal (i : ℕ) : Signal := fun n => W.wt n * theta ((W.coordinate i).val n)
def leak : Signal := fun n => W.wt n * ind (¬Clean σ (L.val n) A T)

lemma at_prime (hi : i ∈ W.I) :
    ∀ n ∈ (Law.prime (W.coordinate i) (W.unit hi)).region (period D.P), Miss D.P W.r i n :=
  fun _ hn => W.roots.miss_under_prime D.env.primes (W.unit hi)
    (atIndex_eq W.start_ok i) hn

lemma prime_approximation (h : Room D X Z V v δ U) (hi : i ∈ W.I) :
    ∃ s : ℝ, W.volume * Row.ratio D L.Q / 5 ≤ s ∧
      ∃ c : ℚ → ℂ, Approx X Z (8*v) (W.primeSignal i) c ∧ c 0 = (s:ℂ) ∧
        ∀ r ∈ centers Z, r ≠ 0 → ‖c r‖ ≤ δ*s := by
  obtain ⟨P,hP,hc,hm⟩ := D.weight_expansion W.card.le W.small W.r
  have hs : CompatiblePeriod P (period D.P) := fun j hj => (hm j hj).1
  have hsmall : P.Small (W.coordinate i).Q Z := by
    refine ⟨hc.trans W.setup.cost_le,?_⟩
    intro j hj
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (hm j hj).2 (Nat.cast_nonneg L.Q)).trans W.setup.moduli
  refine ⟨P.main (W.coordinate i),?_,Fourier.coeff (W.coordinate i) P,?_,coeff_zero ..,
    prime_coefficient W.setup h.quiet h.pos.le W.disj W.card.le W.small hi (W.unit hi) rfl
      (W.prime_works hi) (W.at_prime hi) hs hP⟩
  · rw [main_real (W.unit hi) D.env.primes.pos hs,hP]
    have hlo := D.prime_mean W.disj W.card.le W.small hi (W.prime_works hi) (W.at_prime hi)
    have hmul := mul_le_mul_of_nonneg_left hlo (zero_le_one.trans (totRatio_ge W.setup.qpos))
    apply le_trans _ hmul
    unfold Row.ratio volume
    exact le_of_eq (by ring)
  have he := prime_approx W.setup.margin W.ap (W.band hi) hsmall
  rw [hP] at he
  exact he

lemma prime_central (h : Room D X Z V v δ U) (hi : i ∈ W.I)
    (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    (hx : x ∈ Icc (2*v) (6*v)) :
    W.volume * Row.ratio D L.Q / 10 ≤ smooth (32*v) B (W.primeSignal i) x := by
  obtain ⟨s,hs,c,ha,hc,hg⟩ := W.prime_approximation h hi
  have hs' : 1/5 ≤ s := by nlinarith [W.volume_ge,ratio_large W.setup]
  have hs0 : 0 < s := by linarith
  have he := ha.central W.setup.margin h.pos.le hs' hc hg W.dom.pos h.error hB hb hcost h.tiny hx
  rw [smooth_slice W.dom.pos hB hx _ hs0] at he
  have hh := (le_div_iff₀ hs0).mp (show 1/2 ≤ smooth (32*v) B (W.primeSignal i) x/s by
    linarith [(abs_le.mp he).1])
  linarith

lemma leak_sum :
    (∑ t ∈ Ioc 0 (8*v), W.leak t) * T.card ≤
      (5/D.x^18) * (((32*v:ℕ):ℝ) * W.volume) := by
  have hx := W.setup.x_pos
  have hp := W.volume_pos
  have hsum := sum_le_sum (fun t ht => W.point_leak (t:=t) ht)
  rw [sum_comm] at hsum
  have hmiss := sum_le_sum (s:=W.J) (fun i _ => W.setup.missed_weight W.dom.long W.disj
    W.card.le W.small W.works i)
  rw [sum_const,nsmul_eq_mul,len,Nat.cast_zero,sub_zero] at hmiss
  have hJ := (Nat.cast_le.mpr W.small).trans D.few
  rw [W.count]
  calc
    _ ≤ D.x * (5 * (1/D.x^20) * (↑(8*v:ℕ) * W.volume)) * D.x := by
      apply mul_le_mul _ W.setup.kle (Nat.cast_nonneg _) (by positivity)
      exact (hsum.trans hmiss).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
    _ = 5/D.x^18 * (↑(8*v:ℕ) * W.volume) := by field_simp
    _ ≤ _ := by gcongr; omega

lemma leak_central (h : Room D X Z V v δ U) (hB : B ⊆ Icc 1 v)
    (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    (hx : x ∈ Icc (2*v) (6*v)) : smooth (32*v) B W.leak x * T.card ≤ W.volume := by
  have hp := W.volume_pos
  have hxx := W.setup.x_pos
  have hsum := smooth_bound hB hb hx (f:=W.leak)
    (fun i => mul_nonneg (W.wt_nonneg _) (ind_nonneg _))
  have hu : 5/D.x^18 * U ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    exact h.height.trans (le_self_pow₀ D.env.pos (by decide))
  apply (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)).trans
  rw [div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_right W.leak_sum (Nat.cast_nonneg B.card)).trans
  calc
    _ = (5/D.x^18 * (((32*v:ℕ):ℝ)/B.card)) * W.volume := by ring
    _ ≤ _ := mul_le_of_le_one_left hp.le
      ((mul_le_mul_of_nonneg_left hcost (by positivity)).trans hu)

end Choice
end
end Goldbach.Triple
