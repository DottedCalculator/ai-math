import Analytic.Bessel

/-!
# Third prime by a signed sieve minorant

Under a sparse expansion and *complete* coefficient estimates this module
supplies the entire mixing input. It makes no error assumption about
incomplete exponential sums. The minor arc and near-rational estimates
come from Vaughan's inequality and the prime theorem in progressions.
-/

namespace Goldbach.Fourier
open Finset
noncomputable section

def low (X : ℝ) (Q : ℕ) := ⌊(X/4)/Q⌋₊
def high (X : ℝ) (Q : ℕ) := ⌊(4*X/5)/Q⌋₊

variable {X Z : ℝ} {Q a b N x y : ℕ} {P : Line}

def ThirdLine (Q a b N : ℕ) (hq : 0 < Q) : Line :=
  ⟨minusMod Q N (a+b) % Q,Q,hq⟩

lemma third_class (hq : 0 < Q) (hj : Joint Q a b N) :
    (ThirdLine Q a b N hq).A.Coprime Q := by
  apply Nat.coprime_comm.mp
  apply Nat.coprime_of_dvd
  intro p hp hd hz
  have hc := ((Nat.mod_modEq (minusMod Q N (a+b)) Q).add_right (a+b)).trans
    (minusMod_spec hq N (a+b))
  apply hj p hp hd
  have hh : (ThirdLine Q a b N hq).A + (a+b) ≡ 0 + (a+b) [MOD p] :=
    hz.modEq_zero_nat.add_right _
  rw [zero_add] at hh
  exact (hc.of_dvd hd).symm.trans hh

lemma third_range (hx : 0 < X) (hp : P.A < P.Q) (hq : (P.Q:ℝ) ≤ X/100) :
    Band X P (low X P.Q) (high X P.Q) ∧ (P.val (low X P.Q):ℝ) < X/3 ∧
      3*X/4 < (P.val (high X P.Q):ℝ) := by
  have hq0 : (0:ℝ) < P.Q := by exact_mod_cast P.pos
  have ha : (P.A:ℝ) < P.Q := by exact_mod_cast hp
  have h₁ := (le_div_iff₀ hq0).mp (Nat.floor_le (by positivity : 0 ≤ X/4/P.Q))
  have h₂ := (div_lt_iff₀ hq0).mp (Nat.lt_floor_add_one (X/4/P.Q))
  have h₃ := (le_div_iff₀ hq0).mp (Nat.floor_le (by positivity : 0 ≤ 4*X/5/P.Q))
  have h₄ := (div_lt_iff₀ hq0).mp (Nat.lt_floor_add_one (4*X/5/P.Q))
  refine ⟨⟨Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hq0.le),?_,?_⟩,?_,?_⟩ <;>
    unfold Line.val <;> simp only [low,high,Nat.cast_add,Nat.cast_mul] <;>
    linarith [Nat.cast_nonneg (α:=ℝ) P.A]

lemma third_index (hq : 0 < Q) (hs : (Q:ℝ) ≤ X/100) (hx : 0 < X)
    (hN : Target X N) (h₁ : LeftBand X x) (h₂ : RightBand X y)
    (ha : x ≡ a [MOD Q]) (hb : y ≡ b [MOD Q]) :
    ∃ t ∈ Ioc (low X Q) (high X Q), (ThirdLine Q a b N hq).val t + x + y = N := by
  let P := ThirdLine Q a b N hq
  have hp : P.A < P.Q := Nat.mod_lt _ hq
  obtain ⟨_,hl,hu⟩ := third_range hx hp hs
  obtain ⟨_,hN,hN'⟩ := hN
  obtain ⟨hx₁,hx₂⟩ := h₁
  obtain ⟨hy₁,hy₂⟩ := h₂
  have hlo : P.val (low X Q) + (x+y) < N := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    change (P.val (low X Q):ℝ) < X/3 at hl
    linarith
  have hhi : N ≤ P.val (high X Q) + (x+y) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    change 3*X/4 < (P.val (high X Q):ℝ) at hu
    linarith
  have hpa : P.A ≤ P.val (low X Q) := Nat.le_add_right ..
  have hmod : P.A + (x+y) ≡ N [MOD Q] :=
    ((Nat.mod_modEq (minusMod Q N (a+b)) Q).add (ha.add hb)).trans
      (minusMod_spec hq N (a+b))
  have h' : P.A ≡ N-(x+y) [MOD Q] := by
    apply Nat.ModEq.add_right_cancel' (x+y)
    rw [Nat.sub_add_cancel (by omega : x+y ≤ N)]
    exact hmod
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add (by omega : P.A ≤ N-(x+y))).mp h'
  change N-(x+y) = P.val t at ht
  refine ⟨t,(P.mem_Ioc ..).mp (mem_Ioc.mpr ⟨by omega,by omega⟩),?_⟩
  change P.val t + x + y = N
  omega

/-- Hypotheses solely about a one-variable function on a third progression.
It may take negative values. The coefficients are complete residue averages. -/
structure Minorant (X Z R A η : ℝ) (P : Line) (W : SievePoly) : Prop where
  small : W.Small P.Q Z
  main : 3/4 ≤ W.main P
  nonzero : cheap P W Z η
  upper : ∀ t ∈ Ioc (low X P.Q) (high X P.Q), W.eval t * theta (P.val t) ≤ A
  away : ∀ t ∈ Ioc (low X P.Q) (high X P.Q),
    0 < W.eval t → (P.val t).Prime → Isolated (P.val t) R

lemma Minorant.support {W : SievePoly} {R A η : ℝ} {t : ℕ}
    (m : Minorant X Z R A η P W) (ht : t ∈ Ioc (low X P.Q) (high X P.Q))
    (he : P.val t + x + y = N) (h : 0 < W.eval t * theta (P.val t)) :
    Third N x y R := by
  have hw := pos_of_mul_pos_left h (theta_nonneg _)
  have hp := theta_pos_iff.mp (pos_of_mul_pos_right h hw.le)
  have he' : N-x-y = P.val t := by omega
  exact ⟨by rwa [he'],by rw [he']; exact m.away t ht hw hp⟩

theorem mix_of_minorant {μ ν f g : Mass} {k : ℕ} {C K η R A : ℝ} {W : SievePoly}
    (M : Margins X Z) (hap : APAt X)
    (hq : 0 < Q) (hs : (Q:ℝ) ≤ X/100) (hN : Target X N)
    (hk : RowConstant K) (hc : 0 < C) (hμ : regular μ Q Z C) (hν : regular ν Q Z C)
    (hf : TestMass f μ k) (hg : TestMass g ν k)
    (hfa : f.Cap (Z/X)) (hga : g.Cap (Z/X))
    (hf' : f.On fun x => LeftBand X x ∧ x ≡ a [MOD Q])
    (hg' : g.On fun y => RightBand X y ∧ y ≡ b [MOD Q])
    (hη : 0 ≤ η) (hcost : η * ((k:ℝ)^3 * (C*K)) ≤ 1/8)
    (m : Minorant X Z R A η (ThirdLine Q a b N hq) W) :
    Nonempty (Mixer f g N R A) := by
  let P := ThirdLine Q a b N hq
  have hp : P.A < P.Q := Nat.mod_lt _ hq
  have hb := (third_range M.Xpos hp hs).1
  let l := low X Q
  let h := high X Q
  have index : ∀ x y, x ∈ f.carrier ∧ y ∈ g.carrier →
      ∃ t ∈ Ioc l h, P.val t + x + y = N :=
    fun x y hv => third_index hq hs M.Xpos hN (hf' x hv.1).1 (hg' y hv.2).1
      (hf' x hv.1).2 (hg' y hv.2).2
  choose! t ht he using index
  let period := ⌊X⌋₊+1
  have lt : ∀ n : ℕ, (n:ℝ) ≤ X → n < period := fun _ h => Nat.lt_succ_of_le (Nat.le_floor h)
  have hfs : f.On (· < period) := fun x hx => lt x (by linarith [(hf' x hx).1.2,M.x])
  have hgs : g.On (· < period) := fun y hy => lt y (by linarith [(hg' y hy).1.2,M.x])
  refine ⟨⟨fun x y => W.eval (t x y) * theta (P.val (t x y)),
    principalError P W Z N, remainder P W Z l h N period,?_,?_,?_,
    major_budget hk hc hμ hν hf hg hη hcost m.nonzero,
    remainder_budget M hap hb m.small (Nat.succ_pos ⌊X⌋₊) hf.prob hg.prob hfs hgs hfa hga⟩⟩
  · intro x hx y hy
    exact m.upper _ (ht x y ⟨hx,hy⟩)
  · intro x hx y hy
    exact m.support (ht x y ⟨hx,hy⟩) (he x y ⟨hx,hy⟩)
  intro x hx y hy
  have had := he x y ⟨hx,hy⟩
  have hv := remainder_value (W:=W) (Z:=Z) (Nat.succ_pos ⌊X⌋₊)
    (lt _ hb.high) (ht x y ⟨hx,hy⟩) had
  change (remainder P W Z l h N period).value x y = (residual P W Z (t x y)).re at hv
  rw [hv,residual,Complex.sub_re,←Complex.ofReal_mul,Complex.ofReal_re,major_value M had W]
  have hmain : 3/4 ≤ W.main P := m.main
  linarith

end
end Goldbach.Fourier
