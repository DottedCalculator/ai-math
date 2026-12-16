import Goldbach.Strings.Statement
import Goldbach.Weights.RowGeometry

/-! # Turn two marked sets of positions into reflected strings -/
namespace Goldbach.Strings
open Finset Weights
noncomputable section

structure Layout (X c : ℝ) (d A Q : ℕ) (S : Finset ℕ) : Prop extends RowFrame S d A Q where
  positive : 0 < A
  multiple_d : d ∣ A
  even : ∀ i ∈ S, 2 ∣ i
  common : ∀ p : ℕ, p.Prime → p ∣ A → ∀ i ∈ S, p ∣ i
  short : (A:ℝ) ≤ H X
  separated : Apart S (c*H X)

def Left (X c : ℝ) (d : ℕ) (U : Finset ℕ) (x : ℕ) :=
  LeftBand X x ∧ x ≡ 1 [MOD d] ∧ Block .first (c*H X) U x

def Right (X c : ℝ) (d N : ℕ) (U : Finset ℕ) (x y : ℕ) :=
  RightBand X y ∧ Signs N d y ∧ Block .second (c*H X) U y ∧ Third N x y (c*H₀ X)

def Matches (X c M : ℝ) (d N : ℕ) (U : Finset ℕ) :=
  Many M fun x => Left X c d U x ∧ Many M (Right X c d N U x)

variable {X c M : ℝ} {d n N A Q x y : ℕ} {S U : Finset ℕ}
  (F : Layout X c d A Q S) (hs : U ⊆ S) (hU : U.card = n+1)
include F hs

lemma good_gaps : GoodVector X c d (gaps hU) := by
  intro i
  let u := U.orderEmbOfFin hU i.castSucc
  let v := U.orderEmbOfFin hU i.succ
  have hu : u ∈ S := hs (U.orderEmbOfFin_mem _ _)
  have hv : v ∈ S := hs (U.orderEmbOfFin_mem _ _)
  have h : u < v := (U.orderEmbOfFin hU).strictMono Fin.castSucc_lt_succ
  have h' : (u:ℝ) < v := by exact_mod_cast h
  have hlo := F.separated v hv u hu h.ne'
  rw [abs_of_pos (sub_pos.mpr h')] at hlo
  change c*H X ≤ ((v-u:ℕ):ℝ) ∧ ((v-u:ℕ):ℝ) ≤ H X ∧ Even (v-u) ∧ d ∣ v-u
  rw [Nat.cast_sub h.le]
  exact ⟨hlo.le,(sub_le_self _ (Nat.cast_nonneg _)).trans
    ((Nat.cast_le.mpr (F.bound v hv)).trans F.short),
    even_iff_two_dvd.mpr (Nat.dvd_sub (F.even v hv) (F.even u hu)),
    Nat.dvd_sub (F.multiple v hv) (F.multiple u hu)⟩

def up {n : ℕ} {U : Finset ℕ} (h : U.card = n+1) (x : ℕ) : StringOf n :=
  fun i => x + U.orderEmbOfFin h i

def down {n : ℕ} {U : Finset ℕ} (h : U.card = n+1) (y : ℕ) : StringOf n :=
  fun i => y - U.orderEmbOfFin h i

lemma ascending (hA : (A:ℝ) ≤ X/100) (hx : Left X c d U x) :
    Ascending X c d (gaps hU) (up hU x) := by
  obtain ⟨⟨hl,hu⟩,hx,hb⟩ := hx
  have hstep (i : Fin n) : up hU x i.castSucc + gaps hU i = up hU x i.succ := by
    rw [up,up,add_assoc,gaps_step]
  have hp (i : Fin (n+1)) : (up hU x i).Prime := hb.prime _ (U.orderEmbOfFin_mem _ _)
  refine ⟨fun i j h => Nat.add_lt_add_left ((U.orderEmbOfFin hU).strictMono h) _,hstep,?_,
    hp,?_,fun i => hb.isolated _ (U.orderEmbOfFin_mem _ i),?_⟩
  · intro i
    refine ⟨gaps_pos hU i,hp _,by rw [hstep]; exact hp _,?_⟩
    intro p h₁ h₂ hpr
    rw [hstep] at h₂
    obtain ⟨a,ha,he⟩ := hb.between _ (U.orderEmbOfFin_mem _ i.castSucc)
      _ (U.orderEmbOfFin_mem _ i.succ) p h₁ h₂ hpr
    simp only [Side.atPos] at he
    rw [he] at h₁ h₂
    exact no_between hU i ha (Nat.lt_of_add_lt_add_left h₁) (Nat.lt_of_add_lt_add_left h₂)
  · intro i
    have hu' := Nat.cast_le (α:=ℝ) |>.mpr (F.bound _ (hs (U.orderEmbOfFin_mem hU i)))
    unfold InRange up
    rw [Nat.cast_add]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (U.orderEmbOfFin hU i)]
  intro i
  exact (Nat.add_modEq_left_iff.mpr (F.multiple _ (hs (U.orderEmbOfFin_mem hU i)))).trans hx

lemma reflected (hA : (A:ℝ) ≤ X/100) (hn : Target X N) (hx : Left X c d U x)
    (hy : Right X c d N U x y) :
    Reflected X c d N (gaps hU) (up hU x) (down hU y) (N-x-y) := by
  obtain ⟨⟨hx₁,hx₂⟩,_,_⟩ := hx
  obtain ⟨⟨hy₁,hy₂⟩,hsg,hb,ht⟩ := hy
  obtain ⟨_,hN,hN'⟩ := hn
  have hxp : 0 < X := by linarith [show (0:ℝ) < A by exact_mod_cast F.positive]
  have hyA : A ≤ y := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  have hbound (i : Fin (n+1)) := F.bound _ (hs (U.orderEmbOfFin_mem hU i))
  have hle (i : Fin (n+1)) := (hbound i).trans hyA
  have hcast (i : Fin (n+1)) := Nat.cast_le (α:=ℝ) |>.mpr (hbound i)
  have hsub (i : Fin (n+1)) : (down hU y i:ℝ) = (y:ℝ) - U.orderEmbOfFin hU i :=
    Nat.cast_sub (hle i)
  have hsum : x+y ≤ N := Nat.cast_le (α:=ℝ) |>.mp (by push_cast; linarith)
  have hR : (↑(N-x-y:ℕ):ℝ) = (N:ℝ)-x-y := by
    rw [Nat.cast_sub (by omega : y ≤ N-x),Nat.cast_sub (by omega : x ≤ N)]
  have hp (i : Fin (n+1)) : (down hU y i).Prime := hb.prime _ (U.orderEmbOfFin_mem _ _)
  have hstep (i : Fin n) : down hU y i.succ + gaps hU i = down hU y i.castSucc := by
    have := gaps_step hU i
    have := hle i.succ
    unfold down; omega
  have hsign (i : Fin (n+1)) : Signs N d (down hU y i) :=
    hsg.transfer (Side.second.congr (F.multiple _ (hs (U.orderEmbOfFin_mem _ i))) (hle i))
  refine ⟨?_,hstep,?_,hp,?_,fun i => hb.isolated _ (U.orderEmbOfFin_mem _ i),hsign,
    fun i => (hsign i).square,ht.prime,?_,ht.isolated,?_,?_,?_⟩
  · intro i j hj
    have := (U.orderEmbOfFin hU).strictMono hj
    have := hle j
    unfold down; omega
  · intro i
    refine ⟨gaps_pos hU i,hp _,by rw [hstep]; exact hp _,?_⟩
    intro p h₁ h₂ hpr
    rw [hstep] at h₂
    obtain ⟨a,ha,he⟩ := hb.between _ (U.orderEmbOfFin_mem _ i.succ)
      _ (U.orderEmbOfFin_mem _ i.castSucc) p h₁ h₂ hpr
    simp only [Side.atPos] at he
    unfold down at h₁ h₂
    have := (F.bound _ (hs ha)).trans hyA
    have := hle i.succ
    exact no_between hU i ha (by omega) (by omega)
  · intro i
    unfold InRange; rw [hsub]
    constructor <;> linarith [hcast i,Nat.cast_nonneg (α:=ℝ) (U.orderEmbOfFin hU i)]
  · unfold InRange; rw [hR]; constructor <;> linarith
  · intro i j
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [hsub,up,Nat.cast_add]
    linarith [hcast i,hcast j]
  · intro i
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [hsub,hR]
    linarith [Nat.cast_nonneg (α:=ℝ) (U.orderEmbOfFin hU i)]
  intro i
  have := hle i
  unfold up down
  omega

theorem solutions (hA : (A:ℝ) ≤ X/100) (hn : Target X N) (h : Matches X c M d N U) :
    Solutions X c M d N (gaps hU) := by
  apply h.map (fun x => up hU x 0) _ (fun _ _ _ _ => Nat.add_right_cancel)
  intro x hx
  refine ⟨up hU x,rfl,ascending F hs hU hA hx.1,?_⟩
  apply hx.2.map (fun y => (down hU y 0,N-x-y))
  · intro y hy
    exact ⟨down hU y,rfl,reflected F hs hU hA hn hx.1 hy⟩
  intro i j hi hj he
  have h₁ : A ≤ i := Nat.cast_le (α:=ℝ) |>.mp (by linarith [hi.1.1])
  have h₂ : A ≤ j := Nat.cast_le (α:=ℝ) |>.mp (by linarith [hj.1.1])
  have h₃ := F.bound _ (hs (U.orderEmbOfFin_mem hU 0))
  have h₄ : down hU i 0 = down hU j 0 := congrArg Prod.fst he
  unfold down at h₄; omega

end
end Goldbach.Strings
