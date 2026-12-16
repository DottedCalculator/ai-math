import Goldbach.Progressions

/-!
# Prime weight transfer, from odd to arbitrary positions of the rows

Here t is an integer index, and the tested number is A + Qt. A residue
cell for t of modulus m is exactly one class modulo Qm in the original
variable. We keep the nonunit case, since an additional congruence may
conflict with primality.
-/
namespace Goldbach
open Finset Filter
noncomputable section

def theta (n : ℕ) := if n.Prime then Real.log n else 0

lemma theta_nonneg (n : ℕ) : 0 ≤ theta n := by
  unfold theta; split <;> simp [Real.log_natCast_nonneg]

lemma theta_pos_iff {n : ℕ} : 0 < theta n ↔ n.Prime := by
  by_cases h : n.Prime
  · rw [theta,ite_eq_left h]
    exact iff_of_true (Real.log_pos (by exact_mod_cast h.one_lt)) h
  simp [theta,h]

/-- Constants for summation on one progression. A need not be reduced. -/
structure Line where
  A : ℕ
  Q : ℕ
  pos : 0 < Q

def Line.val (P : Line) (t : ℕ) := P.A + P.Q*t

structure Cell where
  m : ℕ
  r : ℕ
  pos : 0 < m

def Cell.hits (u : Cell) (t : ℕ) := t ≡ u.r [MOD u.m]

instance (u : Cell) (t : ℕ) : Decidable (u.hits t) := by unfold Cell.hits; infer_instance

def Cell.indicator (u : Cell) (t : ℕ) : ℝ := if u.hits t then 1 else 0

def Cell.primeDensity (u : Cell) (P : Line) : ℝ :=
  if (P.val u.r).Coprime (P.Q*u.m) then (P.Q:ℝ)/(P.Q*u.m).totient else 0

def APAt (X : ℝ) : Prop :=
  ∀ q a : ℕ, 0 < q → (q:ℝ) ≤ X^(1/256:ℝ) → a.Coprime q →
    ∀ x : ℝ, 1 ≤ x → x ≤ X →
    |weightedPrimes q a x - x / q.totient| ≤ X^(127/128:ℝ)

variable {P : Line} {c : Cell} {l h t : ℕ} {X : ℝ}

lemma Line.mono (P : Line) : StrictMono P.val :=
  fun _ _ h => Nat.add_lt_add_left ((Nat.mul_lt_mul_left P.pos).mpr h) _

lemma Line.mem_Ioc (P : Line) (t l h : ℕ) :
    P.val t ∈ Ioc (P.val l) (P.val h) ↔ t ∈ Ioc l h := by
  simp only [Finset.mem_Ioc,P.mono.lt_iff_lt,P.mono.le_iff_le]

lemma Line.hit (P : Line) (c : Cell) (t : ℕ) :
    P.val t ≡ P.val c.r [MOD P.Q*c.m] ↔ c.hits t :=
  ⟨fun hm => Nat.ModEq.mul_left_cancel' P.pos.ne' (Nat.ModEq.add_left_cancel' P.A hm),
    fun hm => ((show t ≡ c.r [MOD c.m] from hm).mul_left' P.Q).add_left P.A⟩

lemma Line.cell_sum {E : Type*} [AddCommMonoid E] (P : Line) (c : Cell) (l h : ℕ) (f : ℕ → E) :
    (∑ t ∈ Ioc l h with c.hits t, f (P.val t)) =
    ∑ n ∈ Ioc (P.val l) (P.val h) with n % (P.Q*c.m) = P.val c.r % (P.Q*c.m), f n := by
  apply sum_bij (fun t _ => P.val t)
  · intro t ht
    exact mem_filter.mpr ⟨(P.mem_Ioc ..).mpr (mem_filter.mp ht).1,
      (P.hit c t).mpr (mem_filter.mp ht).2⟩
  · exact fun _ _ _ _ h => P.mono.injective h
  · intro n hn
    obtain ⟨hi,hmod⟩ := mem_filter.mp hn
    have he : n ≡ P.val c.r [MOD P.Q*c.m] := hmod
    have ha : P.A ≤ n :=
      (Nat.le_add_right P.A (P.Q*l)).trans (Finset.mem_Ioc.mp hi).1.le
    have h0 : P.val c.r ≡ P.A [MOD P.Q] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    have h1 := ((he.of_dvd (dvd_mul_right _ _)).trans h0).symm
    obtain ⟨t,rfl⟩ := (Nat.modEq_iff_exists_eq_add ha).mp h1
    exact ⟨t,mem_filter.mpr ⟨(P.mem_Ioc ..).mp hi,(P.hit c t).mp he⟩,rfl⟩
  exact fun _ _ => rfl

lemma difference_Ioc {E : Type*} [AddCommGroup E] (f : ℕ → E) (hl : l ≤ h) :
    (∑ n ∈ Ioc l h, f n) = (∑ n ∈ Ioc 0 h, f n) - ∑ n ∈ Ioc 0 l, f n := by
  have hu : Ioc l h ∪ Ioc 0 l = Ioc 0 h := by
    ext n; simp only [mem_union,mem_Ioc]; omega
  have hd : Disjoint (Ioc l h) (Ioc 0 l) :=
    disjoint_left.mpr fun _ ha hb => (Finset.mem_Ioc.mp ha).1.not_ge (Finset.mem_Ioc.mp hb).2
  rw [eq_sub_iff_add_eq,←sum_union hd,hu]

lemma weightedPrimes_nat (q a Y : ℕ) :
    weightedPrimes q a Y = ∑ n ∈ Ioc 0 Y, if n%q=a%q then theta n else 0 := by
  rw [weightedPrimes,Nat.floor_natCast,sum_filter]; rfl

lemma Line.prime_prefix (hp : APAt X) (hc : ((P.Q*c.m:ℕ):ℝ) ≤ X^(1/256:ℝ))
    (hlo : P.Q*c.m ≤ P.val l) (hhi : (P.val h:ℝ) ≤ X) (hlh : l ≤ h) :
    |(∑ t ∈ Ioc l h, c.indicator t * theta (P.val t)) -
        ((h:ℝ)-l) * c.primeDensity P| ≤ 2 * X^(127/128:ℝ) := by
  have hpos := Nat.mul_pos P.pos c.pos
  have hmono := P.mono.monotone hlh
  have hlow : (1:ℝ) ≤ P.val l := by exact_mod_cast hpos.trans_le hlo
  have hu : (P.val l : ℝ) ≤ P.val h := Nat.cast_le.mpr hmono
  have hx : 0 ≤ X := by linarith
  have he : (∑ t ∈ Ioc l h, c.indicator t * theta (P.val t)) =
      ∑ t ∈ Ioc l h with c.hits t, theta (P.val t) := by
    simp only [sum_filter,Cell.indicator,ite_mul,one_mul,zero_mul]
  rw [he,Line.cell_sum P c l h theta,Cell.primeDensity]
  split
  · next hunit =>
    have hap := hp _ _ hpos hc hunit
    have h1 := hap _ hlow (hu.trans hhi)
    have h2 := hap _ (hlow.trans hu) hhi
    rw [sum_filter,difference_Ioc _ hmono, ←weightedPrimes_nat,←weightedPrimes_nat]
    have hd : ((h:ℝ)-l) * ((P.Q:ℝ)/(P.Q*c.m).totient) =
        (P.val h:ℝ)/(P.Q*c.m).totient - (P.val l:ℝ)/(P.Q*c.m).totient := by
      unfold val; push_cast; ring
    rw [hd,abs_le]; constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,
       (abs_le.mp h2).1,(abs_le.mp h2).2]
  · next hbad =>
    rw [sum_eq_zero,mul_zero,sub_zero,abs_zero]
    · positivity
    intro n hn
    obtain ⟨hmem,he⟩ := mem_filter.mp hn
    rw [theta,ite_eq_right]
    intro hprime
    have hlt := hlo.trans_lt (Finset.mem_Ioc.mp hmem).1
    have hco := hprime.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hpos h))
    exact hbad ((show n ≡ P.val c.r [MOD P.Q*c.m] from he).gcd_eq.symm.trans hco)

end
end Goldbach
