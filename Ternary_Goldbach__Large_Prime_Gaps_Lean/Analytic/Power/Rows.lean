import Analytic.Power.Assembly
import Analytic.Sharp.Rows

/-! # Combining the three rows for one system of offsets -/
namespace Goldbach.Power
open Finset Real Weights Triple Sharp
noncomputable section

variable {D : Design} {X Z V δ U R M C : ℝ} {p b A v k K t N q G : ℕ}
  {S : Finset ℕ} {E : Finset Route} {σ : Side} {L : Line}

def fits (E : Finset Route) (i j z : ℕ) :=
  ∃ e ∈ E, i = e.u ∧ j = e.u+e.g ∧ z = e.z

lemma family (W : Window D X Z V 1 A v S σ L)
    (h : Trim D X V Z δ U v p) (had : Admits (2*D.k) K t C U) (hV : (t:ℝ) ≤ V)
    (hS : S.card ≤ K+1) (hd : Strings.Apart S R) (hr : R < A) :
    Triple.Family (trimmed p W R) (2*D.k) K t 1 v C (trimLevel p D.x) U R L σ
      (Hits (2*D.k) S) := by
  apply arbitrary_family W h had.arith had.lower hV hS hd hr
  intro P hP
  simpa only [one_mul] using (show Hits (2*D.k) S P from hP)

lemma linked (h : Selection k S E) (P Q R : Graph)
    (hp : Hits k S P) (hq : Hits k S Q) (hr : Hits k S R) :
    ∃ i j z, fits E i j z ∧ P i j ∧ Q (z+i) (z+j) ∧ R z (z+(j-i)) := by
  obtain ⟨e,he,hl,hm,hz⟩ := h P Q R hp hq hr
  exact ⟨_,_,_,⟨e,he,rfl,rfl,rfl⟩,hl,by rwa [←add_assoc],by rwa [Nat.add_sub_cancel_left]⟩

theorem choose (H : Setup D X Z V q) (ha : (A:ℝ) ≤ Goldbach.H X)
    (hb : 0 < b) (hG : Grid (2*D.k) b G S E) (hF : RowFrame S 1 A q) (hS : S.card ≤ K+1)
    (hAQ : A ≤ q) (hap : APAt X) (ht : Target X N) (hn : 2 ≤ N)
    (hd : ∀ e ∈ E, e.g^b ∣ q) (hn' : ∀ e ∈ E, N ≡ 3 [MOD e.g^b])
    (hclasses : Accepted N b A q D.h S E) (hsize : Dimensions X A q v)
    (hroom : Trim D X V Z δ U v p) (had : Admits (2*D.k) K t C U)
    (hV : (t:ℝ) ≤ V) (hM : 0 < M)
    (hgain : 2*M*trimLevel p D.x ^3 ≤ signalBound (2*D.k) K * ((32*v:ℕ):ℝ))
    (hsep : Strings.Apart S R) (hr : R < A) :
    ∃ e ∈ E, Triples X R M N e.g (Congruences b e.g) := by
  obtain ⟨x,y,z,hsum,hlock,hx,hy,hz⟩ := hclasses
  obtain ⟨a,c,r,h₁,h₂,h₃,tracks⟩ :=
    hsize.place_tracks ht hsum hx hy hz (First b E) (Second b E)
      (fun _ h e he => ((h.of_dvd (hd e he)).add_right _).trans (hlock e he).1)
      (fun _ h e he => (h.of_dvd (hd e he)).trans (hlock e he).2)
  let P : Line := ⟨a,q,H.qpos⟩
  let Q : Line := ⟨c,q,H.qpos⟩
  let L : Line := ⟨r,q,H.qpos⟩
  have ha₁ : Base D X Z V 1 A v S .first P :=
    ⟨H,hF,hap,tracks.left,hAQ,ha,h₁.1,h₁.2⟩
  have ha₂ : Base D X Z V 1 A v S .second Q :=
    ⟨H,hF,hap,tracks.middle,hAQ,ha,h₂.1,h₂.2⟩
  have ha₃ : Base D X Z V 1 A v S .first L :=
    ⟨H,hF,hap,tracks.right,hAQ,ha,h₃.1,h₃.2⟩
  obtain ⟨F⟩ := ha₁.window
  obtain ⟨Y⟩ := ha₂.window
  obtain ⟨J⟩ := ha₃.window
  have rows : Triple.Rows (trimmed p F R) (trimmed p Y R) (trimmed p J R) (2*D.k) K t 1 v C
      (trimLevel p D.x) U R P Q L (Hits (2*D.k) S) (fits E) :=
    ⟨family F hroom had hV hS hsep hr,family Y hroom had hV hS hsep hr,
      family J hroom had hV hS hsep hr,linked hG.select,hsize.nonempty,by have := H.kpos; omega⟩
  obtain ⟨i,j,l,⟨e,he,rfl,rfl,rfl⟩,hw⟩ := rows.extract had (exp_pos _) hM hgain
  obtain ⟨_,_,hu,_,hz',_,hzu⟩ := hG.positions e he
  exact ⟨e,he,triples tracks hb hn he (hn' e he) (hF.bound _ hu) (hF.bound _ hzu)
    (hF.bound _ hz') hw⟩

end
end Goldbach.Power
