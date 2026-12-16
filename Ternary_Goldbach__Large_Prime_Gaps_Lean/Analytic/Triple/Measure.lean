import Analytic.Triple.Window

/-! # The normalized measure on a row and its restriction estimate -/
namespace Goldbach.Triple
open Finset Real Weights _root_.Goldbach.Fourier
noncomputable section

structure Room (D : Design) (X Z V : ℝ) (v : ℕ) (δ U : ℝ) : Prop where
  tight : Tight D
  error : X/Z^4 ≤ ((32*v:ℕ):ℝ)/Z
  margin : 2*V^256 ≤ ((32*v:ℕ):ℝ)
  upper : V^60 ≤ Z
  pos : 0 < δ
  width : 0 < U
  quiet : Quiet D.x δ
  tiny : (δ+6/Z)*U ≤ 1/2
  height : 5*U ≤ D.x

variable {D : Design} {X Z V δ U R : ℝ} {v d A x : ℕ} {B S T : Finset ℕ}
  {σ : Side} {L : Line}

lemma smooth_slice (hv : 0 < v) (hB : B ⊆ Icc 1 v) (hx : x ∈ Icc (2*v) (6*v))
    (f : Signal) {s : ℝ} (hs : 0 < s) :
    ((32*v:ℕ):ℝ)*smooth (32*v) B (slice (32*v) (8*v) f s) x =
      smooth (32*v) B f x / s := by
  have he : (∑ a ∈ B, ∑ b ∈ B, slice (32*v) (8*v) f s (turn (32*v) a b x)) =
      ∑ a ∈ B, ∑ b ∈ B, f (turn (32*v) a b x) / (((32*v:ℕ):ℝ)*s) := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b h
    exact ite_eq_left (turn_inside (hB ha) (hB h) hx)
  unfold smooth
  rw [he]
  simp only [←sum_div]
  have h : ((32*v:ℕ):ℝ) ≠ 0 := by positivity
  rw [div_right_comm _ _ ((B.card:ℝ)^2)]
  field_simp

lemma slice_total {w m : ℕ} (h : w < m) (f : Signal) (s : ℝ) :
    (∑ n ∈ range m, slice m w f s n) = (∑ n ∈ Ioc 0 w, f n) / ((m:ℝ)*s) := by
  have hs : Ioc 0 w ⊆ range m := fun _ hn =>
    mem_range.mpr ((mem_Ioc.mp hn).2.trans_lt h)
  simp only [slice,sum_ite_mem,inter_eq_right.mpr hs,sum_div]

namespace Choice
variable (W : Choice D X Z V d A v S T σ L)

def μ := slice (32*v) (8*v) W.wt W.volume
def signal (R : ℝ) (e : Edge) : Signal :=
  slice (32*v) (8*v) (fun t => W.wt t * ind (marks σ R e (L.val t))) W.volume

lemma volume_pos : 0 < W.volume := D.normal_pos _ _
lemma volume_ge : 1 ≤ W.volume := D.normal_ge _ _

lemma ordinary : Approx X Z (8*v) W.wt (complete .ordinary (period D.P) W.wt) := by
  have he := D.weight_expansion W.card.le W.small W.r
  obtain ⟨P,hP,hc,hm⟩ := he
  have hh : ((8*v:ℕ):ℝ) ≤ X := by
    have h : 0 < W.I.card := W.card.symm ▸ lt_of_lt_of_le (by decide : 0 < 2) W.setup.kpos
    obtain ⟨i,hi⟩ := card_pos.mp h
    exact (W.band hi).upper
  exact ordinary_approx W.setup.margin hh D.env.primes.pos ⟨P,hP,hc.trans W.setup.cost_le,
    fun i h => ⟨(hm i h).1,(hm i h).2.trans W.setup.mod_le⟩⟩

lemma envelope (h : Room D X Z V v δ U) : Envelope (32*v) V W.μ := by
  have hv := W.dom.pos
  have hs := W.volume_pos
  have hl := W.dom.long
  have hV : exp (capLog D.k D.x) ≤ V :=
    (le_mul_of_one_le_left (exp_pos _).le (by linarith [W.setup.huge] : 1 ≤ 8*D.x)).trans
      W.setup.room_cap
  have hV0 := (exp_pos _).trans_le hV
  refine ⟨⟨?_,?_⟩,by positivity,?_,h.margin,?_⟩
  · intro n _
    unfold μ slice
    split
    · exact div_nonneg (W.wt_nonneg _) (by positivity)
    exact le_rfl
  · rw [μ,slice_total (by omega),div_le_iff₀ (by positivity)]
    have hu := (W.setup.total_weight hl W.disj W.card.le W.small W.works).2
    apply hu.trans
    unfold len
    rw [Nat.cast_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega : 8*v ≤ 32*v)) hs.le) (by norm_num)
  · intro n _
    unfold μ slice
    split
    · next ht =>
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_right ((W.bounded ht).trans hV) (by positivity)).trans
        ( mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) W.volume_ge) hV0.le)
    positivity
  intro t ht htv i hi j hj
  have hZ := (pow_le_pow_left₀ (Nat.cast_nonneg _) htv 60).trans h.upper
  exact W.ordinary.major W.setup.margin (by omega) W.volume_ge
    (fun r _ => h.tight.decay W.disj W.card.le W.small W.works r (fun _ _ => trivial))
    h.error ht hZ hi hj

lemma dominated (R : ℝ) (e : Edge) (i : ℕ) :
    0 ≤ W.signal R e i ∧ W.signal R e i ≤ W.μ i := by
  have hn := W.wt_nonneg i
  have hp := W.volume_pos
  unfold signal μ slice
  split
  · dsimp only [ind]
    split
    · rw [mul_one]; exact ⟨by positivity,le_rfl⟩
    simp only [mul_zero,zero_div]
    exact ⟨le_rfl,by positivity⟩
  exact ⟨le_rfl,le_rfl⟩

lemma ordinary_central (h : Room D X Z V v δ U)
    (hB : B ⊆ Icc 1 v) (hb : 0 < B.card) (hcost : ((32*v:ℕ):ℝ)/B.card ≤ U)
    (hx : x ∈ Icc (2*v) (6*v)) :
    smooth (32*v) B W.wt x ≤ 3 * W.volume := by
  let s := realMean .ordinary (period D.P) W.wt
  obtain ⟨hl,hu⟩ := D.weight_mean W.disj W.card.le W.small W.works
  have hs : 1/5 ≤ s := le_trans (div_le_div_of_nonneg_right W.volume_ge (by norm_num)) hl
  have hs0 : 0 < s := by linarith
  have he := W.ordinary.central W.setup.margin h.pos.le hs
    (by rw [complete_zero D.env.primes.pos,mean_cast]) (ordinary_small W.setup h.quiet h.pos.le
      W.disj W.card.le W.small W.works) W.dom.pos h.error hB hb hcost h.tiny hx
  rw [smooth_slice W.dom.pos hB hx W.wt hs0] at he
  have hu' : s ≤ 2*W.volume := hu
  have hh := (div_le_iff₀ hs0).mp (by linarith [(abs_le.mp he).2] :
    smooth (32*v) B W.wt x /s ≤ 3/2)
  linarith

end Choice
end
end Goldbach.Triple
