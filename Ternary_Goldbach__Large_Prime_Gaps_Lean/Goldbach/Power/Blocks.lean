import Goldbach.Window
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort

/-! # A block construction for the edge directions in Lemma 24 -/
namespace Goldbach.Power
open Finset
noncomputable section
open Classical

abbrev Vec (ι : Type) := ι → ℤ

structure Link (ι : Type) where
  z : Vec ι
  u : Vec ι
  h : Vec ι

variable {ι : Type} [LinearOrder ι] {x y : Vec ι} {r : ι}

def TopAt (x : Vec ι) (r : ι) := x r = 1 ∧ ∀ j, r < j → x j = 0
def Leading (x : Vec ι) := ∃ r, TopAt x r
def Below (x : Vec ι) (r : ι) := ∀ j, r ≤ j → x j = 0

structure Direction (e : Link ι) : Prop where
  low : Leading e.u
  top : ∃ i, TopAt e.h i ∧ Below e.z i ∧ Below e.u i

lemma Leading.nonzero (h : Leading x) : x ≠ 0 := by
  obtain ⟨i,hi,_⟩ := h
  intro he
  simp [he] at hi

abbrev Block (n : ℕ) (ι : Type) := Fin n ×ₗ WithBot ι

def pad (a : ℤ) (x : Vec ι) : Vec (WithBot ι) := WithBot.recBotCoe a x

omit [LinearOrder ι] in
@[simp] lemma pad_bot (a : ℤ) (x : Vec ι) : pad a x ⊥ = a := rfl
omit [LinearOrder ι] in
@[simp] lemma pad_coe (a : ℤ) (x : Vec ι) (i : ι) : pad a x i = x i := rfl

omit [LinearOrder ι] in
lemma pad_add (a : ℤ) (x y : Vec ι) :
    pad a (x+y) = pad a x + pad 0 y := by
  funext i
  cases i using WithBot.recBotCoe <;> simp

omit [LinearOrder ι] in
lemma pad_inj {a b : ℤ} (h : pad a x = pad b y) : x = y :=
  funext (fun i => congrFun h (i:WithBot ι))

lemma pad_top (h : TopAt x r) (a : ℤ) : TopAt (pad a x) (r:WithBot ι) := by
  refine ⟨h.1,?_⟩
  intro j hj
  cases j using WithBot.recBotCoe with
  | bot => exact (not_lt_bot hj).elim
  | coe j => exact h.2 _ (WithBot.coe_lt_coe.mp hj)

lemma padded (h : x = 0 ∨ Leading x) : Leading (pad 1 x) := by
  rcases h with rfl|⟨i,hi⟩
  · refine ⟨⊥,rfl,?_⟩
    intro j hj
    cases j using WithBot.recBotCoe with
    | bot => exact (lt_irrefl _ hj).elim
    | coe j => rfl
  exact ⟨_,pad_top hi _⟩

lemma pad_below (h : Below x r) (a : ℤ) : Below (pad a x) (r:WithBot ι) := by
  intro j hj
  cases j using WithBot.recBotCoe with
  | bot => exact (not_lt_of_ge hj (WithBot.bot_lt_coe r)).elim
  | coe j => exact h _ (WithBot.coe_le_coe.mp hj)

variable {n : ℕ} {a b c d : Fin n} {s : WithBot ι} {v w : Vec (WithBot ι)}

def place (a : Fin n) (x : Vec (WithBot ι)) : Vec (Block n ι) :=
  fun i => if (ofLex i).1 = a then x (ofLex i).2 else 0

def diff (a b : Fin n) (x : Vec (WithBot ι)) := place b x - place a x

omit [LinearOrder ι] in
lemma place_add (a : Fin n) (x y : Vec (WithBot ι)) :
    place a (x+y) = place a x + place a y := by
  funext i
  simp only [place,Pi.add_apply]
  split <;> simp

omit [LinearOrder ι] in
lemma diff_add (a b : Fin n) (x y : Vec (WithBot ι)) :
    diff a b (x+y) = diff a b x + diff a b y := by
  rw [diff,diff,diff,place_add,place_add]; abel

omit [LinearOrder ι] in
lemma diff_right (hab : a < b) (v : Vec (WithBot ι)) (i : WithBot ι) :
    diff a b v (toLex (b,i)) = v i := by
  simp [diff,place,hab.ne']

omit [LinearOrder ι] in
lemma diff_left (hab : a < b) (v : Vec (WithBot ι)) (i : WithBot ι) :
    diff a b v (toLex (a,i)) = -v i := by
  simp [diff,place,hab.ne]

lemma place_top (h : TopAt v s) (a : Fin n) : TopAt (place a v) (toLex (a,s)) := by
  refine ⟨by simpa [place] using h.1,?_⟩
  intro j hj
  rw [Prod.Lex.lt_iff,ofLex_toLex] at hj
  dsimp at hj
  unfold place
  split
  · next he => exact h.2 _ ((hj.resolve_left (not_lt_of_ge he.le)).2)
  exact rfl

lemma place_lower (hab : a < b) (x : Vec (WithBot ι)) (i : WithBot ι) :
    Below (place a x) (toLex (b,i)) := by
  intro j hj
  rw [Prod.Lex.le_iff,ofLex_toLex] at hj
  dsimp at hj
  have hb : b ≤ (ofLex j).1 := hj.elim (fun h => h.le) (fun h => h.1.le)
  exact ite_eq_right (hab.trans_le hb).ne'

lemma diff_top (hab : a < b) (h : TopAt v s) : TopAt (diff a b v) (toLex (b,s)) := by
  refine ⟨(diff_right hab _ _).trans h.1,?_⟩
  intro j hj
  rw [diff,Pi.sub_apply,(place_top h b).2 j hj,place_lower hab v s j hj.le,sub_self]

lemma diff_leading (hab : a < b) (h : Leading v) : Leading (diff a b v) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨_,diff_top hab hi⟩

lemma diff_lower (hab : a < b) (h : Below v s) :
    Below (diff a b v) (toLex (b,s)) := by
  intro j hj
  rw [diff,Pi.sub_apply,place_lower hab v s j hj,sub_zero]
  rw [Prod.Lex.le_iff,ofLex_toLex] at hj
  dsimp at hj
  unfold place
  split
  · next he => exact h _ ((hj.resolve_left (not_lt_of_ge he.le)).2)
  exact rfl

lemma diff_inj (hab : a < b) (hcd : c < d) (hv : Leading v)
    (he : diff a b v = diff c d w) : a = c ∧ b = d ∧ v = w := by
  obtain ⟨i,hi,_⟩ := hv
  have h₁ := congrFun he (toLex (a,i))
  have h₂ := congrFun he (toLex (b,i))
  rw [diff_left hab,hi] at h₁
  rw [diff_right hab,hi] at h₂
  have ha : a = c ∨ a = d := by
    by_contra! h
    simp [diff,place,h.1,h.2] at h₁
  have hb : b = c ∨ b = d := by
    by_contra! h
    simp [diff,place,h.1,h.2] at h₂
  have ac : a = c := by omega
  have bd : b = d := by omega
  subst c d
  refine ⟨rfl,rfl,funext ?_⟩
  intro j
  exact (diff_right hab v j).symm.trans
    ((congrFun he (toLex (b,j))).trans (diff_right hab w j))

end
end Goldbach.Power
