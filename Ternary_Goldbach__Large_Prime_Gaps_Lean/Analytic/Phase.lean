import Goldbach.Cells
import OAI.NumberTheory.EgyptianFractions.VaughanEstimate
import OAI.NumberTheory.EgyptianFractions.PeriodicMajorArcs

/-! # Fourier conventions, partial summation and cyclic orthogonality -/
namespace Goldbach.Fourier
open Finset OAI.Problem337 ComplexConjugate
noncomputable section

abbrev e := VaughanBilinear.phase

@[simp] lemma e0 : e 0 = 1 := by simpa using VaughanBilinear.phase_int (0:ℤ)
@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := VaughanBilinear.norm_phase _
lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simpa only [Vaughan.realPhase_eq_bilinear_phase] using RealPhase.phase_add x y
lemma e_sub (x y : ℝ) : e (x-y) = e x * conj (e y) :=
  (VaughanBilinear.phase_mul_conj x y).symm

lemma e_int_mul (z : ℤ) (n : ℕ) : e ((z:ℝ) * n) = 1 := by
  simpa only [Int.cast_mul,Int.cast_natCast] using VaughanBilinear.phase_int (z * (n:ℤ))

lemma e_int_shift (x : ℝ) (z : ℤ) : e (x + z) = e x := by
  rw [e_add,show e z = 1 from VaughanBilinear.phase_int z,mul_one]

lemma e_near (x : ℝ) : ‖e x - 1‖ ≤ 8 * |x| := by
  rw [e,VaughanBilinear.phase_eq_geometric_phase,norm_exp_phase_sub_one]
  have h := Real.abs_sin_le_abs (x:=Real.pi*x)
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  linarith only [h,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg x)]

lemma e_one_iff (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = (k:ℝ) := by
  constructor
  · intro h
    have h1 := RealPhase.two_integerDistance_le_abs_sin x
    have h2 := norm_exp_phase_sub_one x
    unfold e at h
    rw [←VaughanBilinear.phase_eq_geometric_phase, h,sub_self,norm_zero] at h2
    refine ⟨round x,sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
    unfold RealPhase.integerDistance at h1
    linarith only [h1,h2,abs_nonneg (x-↑(round x))]
  rintro ⟨k,rfl⟩
  exact VaughanBilinear.phase_int k

lemma e_cell {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    e (((a:ℝ)-b)/m) = 1 ↔ a ≡ b [MOD m] := by
  rw [e_one_iff, Nat.ModEq.comm,Nat.modEq_iff_dvd]
  have hmp : 0 < (m:ℝ) := by positivity
  constructor
  · rintro ⟨k,hk⟩
    rw [div_eq_iff hmp.ne',mul_comm] at hk
    exact ⟨k,by exact_mod_cast hk⟩
  rintro ⟨k,hk⟩
  refine ⟨k,?_⟩
  rw [div_eq_iff hmp.ne',mul_comm]
  exact_mod_cast hk

lemma e_modEq {a b m : ℕ} {r : ℚ} (hd : r.den ∣ m) (h : a ≡ b [MOD m]) :
    e ((r:ℝ)*a) = e ((r:ℝ)*b) := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd.mp (h.of_dvd hd))
  have hd0 : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hkr : (b:ℝ)-a = r.den * (k:ℝ) := by exact_mod_cast hk
  have he : (r:ℝ)*b = (r:ℝ)*a + ((r.num * k : ℤ):ℝ) := by
    rw [Rat.cast_def,Int.cast_mul]
    field_simp
    linarith only [congrArg (fun z : ℝ => z * (r.num:ℝ)) hkr]
  rw [he,e_int_shift]

lemma orthogonal {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    (∑ k ∈ range m, e ((k:ℝ)/m * (a-b:ℝ))) =
      if a ≡ b [MOD m] then (m:ℂ) else 0 := by
  have ha : (m:ℝ) ≠ 0 := by positivity
  let t := ((a:ℝ)-b)/m
  have h : ∀ k : ℕ, e ((k:ℝ)/m * (a-b:ℝ)) = e t ^ k := by
    intro k
    rw [← VaughanBilinear.phase_nat_mul]
    congr 1
    unfold t; ring
  simp_rw [h]
  by_cases he : a ≡ b [MOD m]
  · rw [ite_eq_left he,show e t = 1 from (e_cell hm a b).mpr he]
    simp
  have hne : e t ≠ 1 := mt (e_cell hm a b).mp he
  have hone : e t ^ m = 1 := by
    rw [← VaughanBilinear.phase_nat_mul,show t * m = (a:ℝ)-b from div_mul_cancel₀ _ ha]
    exact (e_one_iff _).mpr ⟨(a:ℤ)-b, by push_cast; rfl⟩
  rw [ite_eq_right he,geom_sum_eq hne,hone,sub_self,zero_div]

def wave (α : ℝ) (n : ℕ) := e (α * n)

lemma wave_step (α : ℝ) (n : ℕ) : ‖wave α n - wave α (n+1)‖ ≤ 8 * |α| := by
  rw [norm_sub_rev,wave,wave,Nat.cast_add,Nat.cast_one,mul_add,mul_one,e_add,←mul_sub_one,norm_mul,norm_e,one_mul]
  exact e_near _

def series (l h : ℕ) (f : ℕ → ℂ) (α : ℝ) :=
  ∑ n ∈ Ioc l h, f n * wave α n

def geom (l h : ℕ) (α : ℝ) := ∑ n ∈ Ioc l h, wave α n

lemma geom_le {l h : ℕ} {α u : ℝ} (hu : 0 < u)
    (ha : ∀ z : ℤ, u ≤ |α - z|) :
    ‖geom l h α‖ ≤ 1 / u := by
  have harr : u ≤ RealPhase.integerDistance α := ha _
  have h' := hu.trans_le harr
  have heq : Ioc l h = Ico (l+1) (h+1) := by ext n; simp
  rw [geom,heq,sum_Ico_eq_sum_range]
  have ht := RealPhase.norm_sum_shift_phase_le_envelope α 0 (↑(l+1:ℕ)) (h+1-(l+1))
  simp only [RealPhase.envelope,ite_eq_right h'.ne',add_zero,
    Vaughan.realPhase_eq_bilinear_phase] at ht
  simp only [wave,e,Nat.cast_add,Nat.cast_one,Nat.add_sub_add_right]
  push_cast at ht
  apply ht.trans
  exact (min_le_right ..).trans (one_div_le_one_div_of_le hu (by linarith))

/-- Summation by parts with a uniform bound on all partial sums. -/
lemma partial_identity (l h : ℕ) (hl : l ≤ h) (f g : ℕ → ℂ) :
    ∑ n ∈ Ioc l h, f n * g n = (∑ i ∈ Ioc l h, f i) * g (h+1) +
      ∑ n ∈ Ioc l h, (∑ i ∈ Ioc l n, f i) * (g n - g (n+1)) := by
  induction h,hl using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn, sum_Ioc_succ_top hn,sum_Ioc_succ_top hn,
      sum_Ioc_succ_top hn,ih]
    ring

theorem partial_bound {l h : ℕ} {B : ℝ} (f : ℕ → ℂ) (α : ℝ)
    (hl : l ≤ h) (hB : 0 ≤ B)
    (hb : ∀ t, l ≤ t → t ≤ h → ‖∑ i ∈ Ioc l t, f i‖ ≤ B) :
    ‖series l h f α‖ ≤ B * (1 + 8 * h * |α|) := by
  rw [series,partial_identity _ _ hl]
  apply (norm_add_le ..).trans
  rw [norm_mul,wave,norm_e,mul_one]
  have hh : ‖∑ n ∈ Ioc l h, (∑ i ∈ Ioc l n, f i) * (wave α n - wave α (n+1))‖ ≤
      (h:ℝ) * (B * (8 * |α|)) := by
    calc
      _ ≤ ∑ _n ∈ Ioc l h, B * (8 * |α|) := by
        apply norm_sum_le_of_le
        intro n hn
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
        rw [norm_mul]
        exact mul_le_mul (hb n h₁.le h₂) (wave_step α n) (norm_nonneg _) hB
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le h l) (by positivity)
  linarith only [hb h hl le_rfl,hh]

end
end Goldbach.Fourier
