import Analytic.Shared.Budget

/-! # Mixing for an arbitrary sufficiently spread-out first row -/
namespace Goldbach.Shared
open Real Finset Weights _root_.Goldbach.Fourier
noncomputable section
variable {D : Design} {X Z R A : ℝ} {a b Q N : ℕ}
  {ν f g : Mass} {W : SievePoly}

theorem mix (M : Margins X Z) (hap : APAt X)
    (hq : 0 < Q) (hs : (Q:ℝ) ≤ X/100) (hN : Target X N)
    (hu : Control D X Z) (hν : regularRow D Z Q ν)
    (hf : f.total = 1) (hg : TestMass g ν D.k)
    (hfa : f.Cap (Z/X)) (hga : g.Cap (Z/X))
    (hf' : f.On fun x => LeftBand X x ∧ x ≡ a [MOD Q])
    (hg' : g.On fun y => RightBand X y ∧ y ≡ b [MOD Q])
    (hm : ThirdInput D X Z R A (ThirdLine Q a b N hq) W) :
    Nonempty (Mixer f g N R A) := by
  have m := hm.base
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
    packet D P W Z N, remainder P W Z l h N period,?_,?_,?_,
    packet_budget hu hm hf (fun x hx => by linarith [(hf' x hx).1.2,M.x])
      (fun x hx => (hf' x hx).2) hfa hν hg,
    remainder_budget M hap hb m.small (Nat.succ_pos ⌊X⌋₊) hf hg.prob hfs hgs hfa hga⟩⟩
  · intro x hx y hy
    exact m.upper _ (ht x y ⟨hx,hy⟩)
  · intro x hx y hy
    exact m.support (ht x y ⟨hx,hy⟩) (he x y ⟨hx,hy⟩)
  intro x hx y hy
  have had := he x y ⟨hx,hy⟩
  have hv := remainder_value (W:=W) (Z:=Z) (Nat.succ_pos ⌊X⌋₊)
    (lt _ hb.high) (ht x y ⟨hx,hy⟩) had
  change (remainder P W Z l h N period).value x y = (residual P W Z (t x y)).re at hv
  rw [hv,Fourier.residual,Complex.sub_re,←Complex.ofReal_mul,Complex.ofReal_re,major_value M had W,
    packet_value hm]
  have hmain : 3/4 ≤ W.main P := m.main
  linarith

end
end Goldbach.Shared
