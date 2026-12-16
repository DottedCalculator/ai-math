import ThreePairStatement
import ThreePairs

namespace GoldbachPaper.Three
open Filter

private lemma consecutive_iff (p g : ℕ) :
    Goldbach.Gap p g ↔ Consecutive p (p+g) := by
  constructor
  · intro h
    refine ⟨h.left,h.right,Nat.lt_add_of_pos_right h.pos,?_⟩
    intro s hs
    by_cases hi : s ≤ p
    · exact Or.inl hi
    exact Or.inr (le_of_not_gt fun h' => h.empty s (lt_of_not_ge hi) h' hs)
  rintro ⟨hp,hq,hle,h⟩
  exact ⟨by omega,hp,hq,fun s hl hu hs => by have := h s hs; omega⟩

private lemma six_iff (X R : ℝ) (N g p q r : ℕ) :
    Goldbach.Triple.SixPrimes X R N g p q r ↔ Six X R N g p q r := by
  simp only [Six,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    ←consecutive_iff,Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact ⟨by have := h.first; omega,⟨h.pGap.gap,h.qGap.gap,h.rGap.gap⟩,h.distinct,
      by simpa using h.size,⟨h.pGap.lo,h.pGap.hi,h.qGap.lo,h.qGap.hi,h.rGap.lo,h.rGap.hi⟩,
      h.symmetric,h.square,h.signs⟩
  rintro ⟨hs,⟨hp,hq,hr⟩,hd,hsize,⟨p₁,p₂,q₁,q₂,r₁,r₂⟩,he,hf,hg⟩
  exact ⟨by omega,by omega,by omega,⟨hp,p₁,p₂⟩,⟨hq,q₁,q₂⟩,⟨hr,r₁,r₂⟩,
    hd,by simpa using hsize,he,hg,hf⟩

private lemma gaps_iff (Y c : ℝ) (G : Finset ℕ) :
    Goldbach.Triple.Lengths Y c G ↔ Gaps Y c G := by
  constructor
  · intro h
    exact ⟨h.count,fun g hg => ⟨h.even _ hg,h.scale _ hg⟩⟩
  rintro ⟨h,u⟩
  exact ⟨h,fun g hg => (u g hg).1,fun g hg => (u g hg).2⟩

theorem general_iff : Goldbach.Triple.ThreePairs ↔ General := by
  simp only [Goldbach.Triple.ThreePairs,General,Goldbach.NearLinear,Counts,eventually_atTop,
    Goldbach.Triple.Triples,Goldbach.Many,ManyTriples,six_iff,gaps_iff,Goldbach.H₀,H₀]

theorem factorial_iff : Goldbach.Triple.FactorialPairs ↔ Factorial := by
  simp only [Goldbach.Triple.FactorialPairs,Factorial,Goldbach.NearLinear,Counts,eventually_atTop,
    Goldbach.Triple.Triples,Goldbach.Many,ManyTriples,six_iff,gaps_iff,Goldbach.H,H,
    Goldbach.Triple.allOne]

theorem general : General := general_iff.mp Goldbach.three_pairs

theorem factorial : Factorial := factorial_iff.mp Goldbach.factorial_three_pairs

theorem quantitative_iff : Goldbach.Sharp.General ↔ Quantitative := by
  simp only [Goldbach.Sharp.General,Quantitative,eventually_atTop,
    Goldbach.Triple.Triples,Goldbach.Many,ManyTriples,six_iff,gaps_iff,Goldbach.H₀,H₀,
    Goldbach.Sharp.quantity,Goldbach.Sharp.cost,M]

theorem quantitative_factorial_iff : Goldbach.Sharp.Factorial ↔ QuantitativeFactorial := by
  simp only [Goldbach.Sharp.Factorial,QuantitativeFactorial,eventually_atTop,
    Goldbach.Triple.Triples,Goldbach.Many,ManyTriples,six_iff,gaps_iff,Goldbach.H,H,
    Goldbach.Triple.allOne,Goldbach.Sharp.quantity,Goldbach.Sharp.cost,M]

theorem quantitative : Quantitative := quantitative_iff.mp Goldbach.three_pairs_quantitative

theorem quantitative_factorial : QuantitativeFactorial :=
  quantitative_factorial_iff.mp Goldbach.factorial_three_pairs_quantitative

theorem factorial_gap_powers_iff : Goldbach.Power.Factorial ↔ FactorialGapPowers := by
  simp only [Goldbach.Power.Factorial,FactorialGapPowers,eventually_atTop,
    Goldbach.Triple.Triples,Goldbach.Many,ManyTriples,six_iff,gaps_iff,Goldbach.H,H,
    Goldbach.Power.Congruences,Goldbach.Triple.allOne,Goldbach.Sharp.quantity,
    Goldbach.Sharp.cost,M]

theorem factorial_gap_powers : FactorialGapPowers :=
  factorial_gap_powers_iff.mp Goldbach.factorial_gap_powers

open Goldbach.Progression in
theorem progression_iff (A ν : ℝ) (N : ℕ) :
    Condition A ν N ↔ InProgression A ν N := by
  let x := Real.log N
  let T := limit x
  let u := Goldbach.Sharp.cost ν x
  have h (a : ℤ) (b r : ℕ) :
      r ∈ misses a b N (boundary x) ⌊u⌋₊ ↔
        r.Prime ∧ T < r ∧ (r:ℝ) ≤ u ∧ ¬(r:ℤ) ∣ (b:ℤ)*N-a := by
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp h
      obtain ⟨hp,ht,hu⟩ := Goldbach.Weights.mem_primeSlice.mp hm
      exact ⟨hp,Nat.lt_of_floor_lt ht,(Nat.le_floor_iff' hp.ne_zero).mp hu,
        fun h' => hn (Int.natCast_dvd.mp h')⟩
    rintro ⟨hp,ht,hu,hn⟩
    exact Finset.mem_filter.mpr ⟨Goldbach.Weights.mem_primeSlice.mpr
      ⟨hp,(Nat.floor_lt' hp.ne_zero).mpr ht,Nat.le_floor hu⟩,fun h' => hn (Int.natCast_dvd.mpr h')⟩
  have habs (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  constructor
  · rintro ⟨a,b,hc,hb,hb',ha,hs⟩
    refine ⟨a,b,hc,hb,hb',(habs a).symm.trans_le ha,?_⟩
    intro P hp
    apply le_trans _ hs
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => (h a b r).mpr (hp r hr))
      (fun _ _ _ => by positivity)
  rintro ⟨a,b,hc,hb,hb',ha,hs⟩
  exact ⟨a,b,hc,hb,hb',(habs a).trans_le ha,hs _ (fun _ hr => (h a b _).mp hr)⟩

theorem under_condition_iff : Goldbach.Progression.Large ↔ UnderCondition := by
  simp only [Goldbach.Progression.Large,UnderCondition,progression_iff,eventually_atTop,
    Goldbach.Triple.Triples,Goldbach.Many,ManyTriples,six_iff,gaps_iff,Goldbach.H,H,
    Goldbach.Sharp.quantity,Goldbach.Sharp.cost,M]

theorem under_condition : UnderCondition :=
  under_condition_iff.mp Goldbach.three_pairs_under_condition

end GoldbachPaper.Three
