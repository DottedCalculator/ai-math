import Goldbach.Weights.Expansion

/-! # Counting sparse terms by their logarithmic price -/
namespace Goldbach.Weights
open Finset Real
noncomputable section

def short (U : Flags) (f : Flags → ℝ) (R : ℝ) : Prop :=
  ∀ A ⊆ U, |f A| ≤ 1 ∧ (f A ≠ 0 → logCost A ≤ R)

def allowed (U : Flags) (f : Flags → ℝ) := U.powerset.filter (fun A => f A ≠ 0)

def costSum (U : Flags) := ∑ u ∈ U, 1 / (u.2:ℝ)^2

variable {P I : Finset ℕ} {U V A B : Flags} {R S : ℝ} {f g : Flags → ℝ}

lemma short.join (hf : short U f R) (hg : short V g S) :
    short (U ∪ V) (Weights.join U V f g) (R+S) := by
  intro A ha
  have h1 := hf (A ∩ U) inter_subset_right
  have h2 := hg (A ∩ V) inter_subset_right
  rw [Weights.join,abs_mul]
  refine ⟨(mul_le_mul h1.1 h2.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _),?_⟩
  intro h
  have he : A ∩ U ∪ A ∩ V = A := by rw [←inter_union_distrib_left,inter_eq_left.mpr ha]
  have hu := sum_union_inter (s₁:=A∩U) (s₂:=A∩V) (f:=fun i : Flag => Real.log i.2)
  rw [he] at hu
  have hA := h1.2 (left_ne_zero_of_mul h)
  have hB := h2.2 (right_ne_zero_of_mul h)
  have hn := cost_nonneg (A ∩ U ∩ (A ∩ V))
  unfold logCost at *
  linarith

lemma Profile.short {a : Family} {b : ℝ} {k : ℕ} (H : Profile P k a b R)
    (I : Finset ℕ) : Weights.short (I ×ˢ P) (coeff I a b R) R := by
  intro A ha
  refine ⟨(coeff_dom I P a b R _ ha).trans (H.bounded ha),fun hn => ?_⟩
  have hc : load b A ≤ R := by
    by_contra hc
    exact hn (ite_eq_right hc)
  exact (le_add_of_nonneg_right (mul_nonneg H.surcharge (Nat.cast_nonneg _))).trans hc

lemma Cancels.short_proj {a : Family} {b β : ℝ} {k : ℕ} (H : Cancels P k a b β R)
    (I : Finset ℕ) : Weights.short (I ×ˢ P) (projected I P a b R) R := by
  intro A ha
  refine ⟨(H.dom I _ ha).trans (H.bounded ha),fun hn => ?_⟩
  by_contra h
  have hm : multiplier P a b R (load b A) = 0 := by
    apply sum_eq_zero
    intro s hs
    have hh := (mem_filter.mp hs).2
    unfold load at hh
    linarith [price_nn H.surcharge s, mul_nonneg H.surcharge (Nat.cast_nonneg (α:=ℝ) A.card)]
  exact hn (by simp [projected,hm])

lemma terms_bound (h : short U f R) (hP : Primes P) (hU : HasCols U P) :
    ((allowed U f).card:ℝ) ≤ exp (2*R + costSum U) := by
  have he : ∀ A ⊆ U, exp (-(2 * logCost A)) = ∏ u ∈ A, 1 / (u.2:ℝ)^2 := by
    intro A ha
    rw [logCost,mul_sum,←sum_neg_distrib,exp_sum]
    apply prod_congr rfl
    intro i hi
    have hp : 0 < (i.2:ℝ) := by exact_mod_cast (hP _ (hU i (ha hi))).pos
    rw [exp_neg, two_mul, exp_add,exp_log hp,one_div,sq]
  rw [exp_add]
  calc
    _ = ∑ _ ∈ allowed U f, (1:ℝ) := by simp
    _ ≤ ∑ A ∈ allowed U f, exp (2*R) * ∏ u ∈ A, 1/(u.2:ℝ)^2 := by
      apply sum_le_sum
      intro A ha
      obtain ⟨ha,hn⟩ := mem_filter.mp ha
      have hs := mem_powerset.mp ha
      rw [← he _ hs,←exp_add,Real.one_le_exp_iff]
      linarith [(h A hs).2 hn]
    _ ≤ exp (2*R) * exp (costSum U) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine le_trans (b := ∑ A ∈ U.powerset, ∏ u ∈ A, 1/(u.2:ℝ)^2) ?_ ?_
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
      rw [←prod_one_add]
      unfold costSum
      rw [exp_sum]
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun u _ => by rw [add_comm]; exact Real.add_one_le_exp _)

def used (A : Flags) := A.image Prod.snd

lemma used_sub (h : HasCols A P) : used A ⊆ P := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact h a ha

lemma used_cols (A : Flags) : HasCols A (used A) :=
  fun _ ha => mem_image_of_mem _ ha

lemma cost_sub (h : HasCols A P) (hp : Primes P) :
    log (period (used A)) ≤ logCost A := by
  have hh := hp.sub (used_sub h)
  rw [period,Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hh p h).ne_zero)]
  exact sum_image_le_of_nonneg fun i _ => Real.log_natCast_nonneg _

lemma amp_terms (U : Flags) (f : Flags → ℝ) (r : Flag → ℕ) (n : ℕ) :
    amplitude U r f n = ∑ A ∈ allowed U f, f A * basis r A n := by
  rw [amplitude,allowed,sum_filter]
  apply sum_congr rfl
  intro A _
  by_cases h : f A = 0 <;> simp [h]

/-- The square has a residue-class expansion of cost exp(6R+2E), with
moduli at most exp(2R), all dividing the squarefree ambient period. -/
theorem square_expansion (hp : Primes P) (hu : HasCols U P) (hf : short U f R)
    (r : Flag → ℕ) : Expansion (period P) (exp (2*R)) (exp (6*R+2*costSum U))
      (squareWeight U r f) := by
  let V := allowed U f
  let pair := fun (u : Flags × Flags) n =>
    f u.1 * basis r u.1 n * (f u.2 * basis r u.2 n)
  have hpair : squareWeight U r f = fun n => ∑ u ∈ V ×ˢ V, pair u n := by
    funext n
    rw [squareWeight,amp_terms,sq,sum_mul_sum,sum_product]
  rw [hpair]
  apply Expansion.weaken (B:=∑ _u ∈ V ×ˢ V, exp (2*R))
  · apply Expansion.sum
    rintro ⟨A,B⟩ hm
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have hasa : HasCols A P := fun _ hi => hu _ (mem_powerset.mp ha hi)
    have hasb : HasCols B P := fun _ hi => hu _ (mem_powerset.mp hb hi)
    have sa := hf _ (mem_powerset.mp ha)
    have sb := hf _ (mem_powerset.mp hb)
    let T := used A ∪ used B
    have hsub : T ⊆ P := union_subset (used_sub hasa) (used_sub hasb)
    have hpos := (hp.sub hsub).pos
    have hsize : (period T:ℝ) ≤ exp (2*R) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      have habt : used (A ∪ B) = T := image_union _ _
      have hcols : HasCols (A ∪ B) P := by
        intro i hi; exact hu _ (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb) hi)
      have hbound := cost_sub hcols hp
      rw [habt] at hbound
      apply hbound.trans
      have hh := sum_union_inter (s₁:=A) (s₂:=B) (f:=fun i : Flag => Real.log i.2)
      have hn := cost_nonneg (A∩B)
      have h₁ := sa.2 ha'
      have h₂ := sb.2 hb'
      unfold logCost at *
      linarith
    have hper : ∀ t n, t ≡ n [MOD period T] → pair (A,B) t = pair (A,B) n := by
      intro t n h
      simp only [pair,basis_periodic (P:=T) (A:=A) (fun _ hi => mem_union_left _ (used_cols A _ hi)) r h,
        basis_periodic (P:=T) (A:=B) (fun _ hi => mem_union_right _ (used_cols B _ hi)) r h]
    have hbnd : ∀ n, |pair (A,B) n| ≤ 1 := by
      intro n
      simp only [pair,abs_mul]
      have aux {x y : ℝ} (h : x ≤ 1) (h' : y ≤ 1) (h₀ : 0 ≤ y) : x*y ≤ 1 :=
        (mul_le_mul h h' h₀ zero_le_one).trans_eq (one_mul _)
      exact aux (aux sa.1 (basis_le_one hp hasa _ _) (abs_nonneg _))
        (aux sb.1 (basis_le_one hp hasb _ _) (abs_nonneg _)) (by positivity)
    exact (Expansion.periodic hpos (per_dvd hsub) hsize hper hbnd).weaken (by simpa)
  · rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    have hs := terms_bound hf hp hu
    calc
      _ ≤ exp (2*R + costSum U) * exp (2*R + costSum U) * exp (2*R) := by
        unfold V; gcongr
      _ = _ := by rw [←exp_add,←exp_add]; congr 1; ring

end
end Goldbach.Weights
