import Analytic.Minor

/-! # Minor arcs for one sieve cell, with arbitrary congruence modulus -/
namespace Goldbach.Fourier
open Finset
noncomputable section

lemma minor_interval {X Z α : ℝ} {a : ℤ} {l h q : ℕ} (M : Margins X Z)
    (hlow : X/5 ≤ l) (hlh : l ≤ h) (hhigh : (h:ℝ) ≤ X)
    (hl : Z^14 ≤ (q:ℝ)) (hu : q ≤ depth X Z)
    (hq : 0 < q) (hcop : IsCoprime a (q:ℤ)) (happ : |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖primeSeries l h α‖ ≤ 10 * (X/Z^6) := by
  have hm : (l:ℝ) ≤ h := by exact_mod_cast hlh
  have h₁ := minor_prefix M hlow (hm.trans hhigh) hl hu hq hcop happ
  have h₂ := minor_prefix M (hlow.trans hm) hhigh hl hu hq hcop happ
  have he : primeSeries l h α = primeSeries 0 h α - primeSeries 0 l α :=
    difference_Ioc (fun i => (theta i:ℂ)*wave α i) hlh
  rw [he]
  apply (norm_sub_le ..).trans
  linarith only [h₁,h₂]

/-- Project onto a residue class by *averaging*, so that the size of the
modulus does not multiply the upper bound. -/
theorem filter_series {d : ℕ} (hd : 0 < d) (a : ℕ) (S : Finset ℕ) (f : ℕ → ℂ) (α : ℝ)
    {B : ℝ} (h : ∀ j ∈ range d, ‖∑ n ∈ S, f n * wave (α + j/(d:ℝ)) n‖ ≤ B) :
    ‖∑ n ∈ S with n % d = a % d, f n * wave α n‖ ≤ B := by
  have he : (d:ℂ) * (∑ n ∈ S with n % d = a % d, f n * wave α n) =
      ∑ j ∈ range d, e (-(j:ℝ)/d * a) * ∑ n ∈ S, f n * wave (α + j/(d:ℝ)) n := by
    simp only [sum_filter,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro n _
    have hi (j : ℕ) : e (-(j:ℝ)/d * a) * (f n * wave (α+j/(d:ℝ)) n) =
        e ((j:ℝ)/d * (n-a:ℝ)) * (f n * wave α n) := by
      unfold wave
      have heq : -(j:ℝ)/d * a + (α+j/(d:ℝ))*n =
          j/(d:ℝ) * (n-a:ℝ) + α*n := by ring
      calc
        _ = f n * e (-(j:ℝ)/d * a + (α+j/(d:ℝ))*n) := by rw [e_add]; ring
        _ = _ := by rw [heq,e_add]; ring
    simp_rw [hi]
    rw [← sum_mul,orthogonal hd]
    by_cases hab : n ≡ a [MOD d]
    · rw [ite_eq_left hab, ite_eq_left (show n%d = a%d from hab)]
    rw [ite_eq_right hab, ite_eq_right (show ¬n%d = a%d from hab),mul_zero,zero_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [← Complex.norm_natCast (n:=d), ← norm_mul,he,Complex.norm_natCast]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ range d, B := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_e,one_mul]
      exact h j hj
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

structure Band (X : ℝ) (P : Line) (l h : ℕ) : Prop where
  ord : l ≤ h
  low : X/5 ≤ (P.val l:ℝ)
  high : (P.val h:ℝ) ≤ X

variable {X Z α : ℝ} {P : Line} {l h : ℕ}

lemma Band.upper (hb : Band X P l h) : (h : ℝ) ≤ X := by
  exact (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ P.pos).trans
    (Nat.le_add_left _ _))).trans hb.high

def cellSeries (P : Line) (c : Cell) (l h : ℕ) (β : ℝ) :=
  series l h (fun t => ((c.indicator t * theta (P.val t):ℝ):ℂ)) β

lemma cellSeries_norm (P : Line) (c : Cell) (l h : ℕ) (α : ℝ) :
    ‖cellSeries P c l h (P.Q * α)‖ =
      ‖∑ n ∈ Ioc (P.val l) (P.val h) with n % (P.Q*c.m) = P.val c.r % (P.Q*c.m),
         (theta n:ℂ) * wave α n‖ := by
  rw [← P.cell_sum c l h (fun n => (theta n:ℂ) * wave α n)]
  have he : ∀ t, wave α (P.val t) = wave α P.A * wave (P.Q * α) t := by
    intro t
    rw [wave,wave,wave,← e_add,Line.val,Nat.cast_add,Nat.cast_mul]
    congr 1; ring
  have heq : ∑ t ∈ Ioc l h with c.hits t, (theta (P.val t):ℂ) * wave α (P.val t) =
      wave α P.A * cellSeries P c l h (P.Q*α) := by
    unfold cellSeries series
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [he,Cell.indicator]
    split <;> simp; ring
  rw [heq,norm_mul,wave,norm_e,one_mul]

theorem minor_cell (M : Margins X Z) (hb : Band X P l h)
    (c : Cell) (hm : ((P.Q*c.m:ℕ):ℝ) ≤ Z) (hf : Far X Z α) :
    ‖cellSeries P c l h α‖ ≤ 10 * (X/Z^6) := by
  let β := α/P.Q
  have hβ : (P.Q:ℝ)*β = α := mul_div_cancel₀ _ (by exact_mod_cast P.pos.ne')
  rw [← hβ,cellSeries_norm]
  refine filter_series (Nat.mul_pos P.pos c.pos) (P.val c.r) _
    (fun n => (theta n:ℂ)) β ?_
  intro j _
  obtain ⟨a,q,hl,hu,hq,hcop,happ⟩ :=
    far_approx M c.pos P.pos hm (show Far X Z (P.Q*β) by rwa [hβ]) j
  rw [Nat.cast_mul]
  exact minor_interval M hb.low (P.mono.monotone hb.ord) hb.high hl hu hq hcop happ

end
end Goldbach.Fourier
