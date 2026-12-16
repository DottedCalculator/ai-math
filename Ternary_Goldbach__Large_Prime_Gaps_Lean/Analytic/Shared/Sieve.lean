import Analytic.Shared.Mixer
import Analytic.Shared.Control
import Goldbach.Shared.Pool

/-! # Construct a sieve stable under restrictions of the first row -/
namespace Goldbach.Shared
open Real Filter Finset Weights _root_.Goldbach.Fourier
noncomputable section

variable {D : Design} {X Z V M c w : ℝ} {Q d A k : ℕ} {S : SetP}

lemma sample_cap {g ν : Mass} (hg : TestMass g ν k) (hc : ν.Cap (V/X)) :
    g.Cap (V/X * (k:ℝ)^3) := by
  intro x hx
  have hd := hg.dom (fun n => if n = x then 1 else 0)
    (fun n => by split <;> norm_num)
  simp only [Mass.avg,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left hx,
    ite_eq_left (hg.subset hx)] at hd
  rw [mul_comm]
  exact hd.trans (mul_le_mul_of_nonneg_left (hc _ (hg.subset hx)) (by positivity))

theorem make_sieve (H : Setup D X Z V Q) (ctrl : Control D X Z) (ht : Tolerable D.x 1)
    (hap : APAt X) (hs : (Q:ℝ) ≤ X/100)
    (F : Frame S d A) (ha : (A:ℝ) ≤ Goldbach.H X) (cov : Cover A Q D.h D.k)
    (hc : 0 ≤ c*H₀ X) (hc' : c*H₀ X ≤ H₀ X)
    (few : FewNeighbours Q D.h (c * H₀ X))
    (hv : 1 ≤ V) (hw : 0 < w) (hw' : w ≤ 1)
    (hcap : V/X*(D.k:ℝ)^3/w ≤ Z/X)
    (hM : M * (V/X*(D.k:ℝ)^3*V) ≤ 1/4) :
    ∃ U : Sieve X c M D.k A S, Robust U w := by
  have hx := H.X_pos
  have hv0 : 0 < V := by linarith
  let ok : Side → ℕ → Mass → Prop :=
    fun σ a μ => μ.On (fun x => σ.band X x ∧ x ≡ a [MOD Q]) ∧
      μ.Cap (V/X) ∧ regularRow D Z Q μ
  have hbase : V/X*(D.k:ℝ)^3 ≤ Z/X :=
    (le_div_self (by positivity) hw hw').trans hcap
  have hm : ∀ a b N, Target X N → Joint Q a b N →
      ∀ ν g, ok .second b ν → TestMass g ν D.k →
      ∀ f : Mass, f.total = 1 → f.Cap (Z/X) →
        f.On (fun x => LeftBand X x ∧ x ≡ a [MOD Q]) →
          Nonempty (Mixer f g N (c*H₀ X) V) := by
    intro a b N hn hj ν g ho hg f hf hfc hres
    let P := ThirdLine Q a b N H.qpos
    obtain ⟨W,hW⟩ := third_input H ht P rfl (Nat.mod_lt _ H.qpos)
      (third_class H.qpos hj) hc hc' few
    exact mix H.margin hap H.qpos hs hn ctrl ho.2.2 hf hg hfc
      (fun _ h => (sample_cap hg ho.2.1 _ h).trans hbase)
      hres (fun _ h => ho.1 _ (hg.subset h)) hW
  have issue : ∀ (σ : Side) (a : ℕ) (T : Finset ℕ), T ⊆ S → T.card = D.k →
      Sparse A Q a D.h → Allowed σ Q a T → ∃ μ, Sample σ X (V/X) A Q a T μ ∧ ok σ a μ := by
    intro σ a T hT hcard hsp hall
    obtain ⟨μ,hμ,hreg⟩ := sample_input H hap F cov.multiple ha σ a T hT hcard hsp hall
    exact ⟨μ,hμ,fun _ h => ⟨hμ.band _ h,hμ.residue _ h⟩,hμ.cap,hreg⟩
  have base : ∀ a b N, Target X N → Joint Q a b N →
      ∀ μ ν, ok .first a μ → ok .second b ν →
        ∀ f g, TestMass f μ D.k → TestMass g ν D.k → Nonempty (Mixer f g N (c*H₀ X) V) := by
    intro a b N hn hj μ ν ho ho' f g hf hg
    exact hm a b N hn hj ν g ho' hg f hf.prob
      (fun _ hi => (sample_cap hf ho.2.1 _ hi).trans hbase)
      (fun _ hi => ho.1 _ (hf.subset hi))
  let U : Sieve X c M D.k A S :=
    ⟨Q,D.h,cov,V/X,V,by positivity,hv0,hM,ok,issue,base⟩
  refine ⟨U,hw,?_,?_,?_⟩
  · have hZ : Z ≤ X := by linarith [H.roomZ]
    have h := hcap.trans ((div_le_one hx).mpr hZ)
    exact (div_le_one hw).mp h
  · change M * (V/X * (D.k:ℝ)^3) ≤ 1/2
    apply le_of_mul_le_mul_right _ hv0
    linarith only [hM,hv]
  intro a b N hn hj ν g ho hg f hf hfc hres
  exact hm a b N hn hj ν g ho hg f hf (fun _ hi => (hfc _ hi).trans hcap) hres

end
end Goldbach.Shared
