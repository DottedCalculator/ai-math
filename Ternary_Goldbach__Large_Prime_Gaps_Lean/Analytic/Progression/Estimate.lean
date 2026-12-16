import Analytic.Progression.Scales

/-! # The exceptional positions on the third row

The terms with a prime factor above the cutoff avoid a whole interval
of smaller primes. An upper sieve for that interval suffices, so no
prime-counting estimate for individual residue classes is needed.
-/
namespace Goldbach.Progression
open Real Filter Finset Weights Sharp LongGapsBetweenPrimes
noncomputable section
open Classical

variable {Y D p u R N b : ℕ} {x A ν : ℝ} {a : ℤ}

def sieveFactor (A : ℝ) (p : ℕ) := 68 * exp 6 ^ 2 * (A+p+5)
def loss (A : ℝ) (p : ℕ) := 7 * (2*A+13+sieveFactor A p)

lemma loss_pos (hA : 1 ≤ A) (p : ℕ) : 0 < loss A p := by
  have : 0 < A := by linarith
  unfold loss sieveFactor; positivity

lemma sifted_bound (hA : 1 ≤ A) (c : Cutoff p x) (hl : 1 ≤ log (log x))
    (hy : x ≤ Y) (hY : 256 ≤ Y) (hb : 0 < b) (hb' : (b:ℝ) ≤ (log x)^A) (a : ℤ) :
    ((sifted Y a b (start A p x) (cut p x)).card:ℝ) ≤
      sieveFactor A p * (Y*log (log x)/log x) := by
  let u := cut p x
  let R := start A p x
  have h₀ := c.logs_pos
  have h₁ : 0 < log (log x) := by linarith
  have hxy := log_le_log c.pos hy
  have hly : 1 ≤ log Y := by linarith [c.logs]
  have hly' : 0 < log Y := by linarith
  have hy' : u ≤ Y := Nat.cast_le.mp (c.small.trans hy)
  obtain ⟨hR,_,hR'⟩ := start_bounds hA c
  have h : (euler (primeSlice u Y)) ≤ exp 6 * (2*log Y) / (log x/2) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ euler (primeSlice u Y) * euler u.primesLE :=
        mul_le_mul_of_nonneg_left (c.height.trans (euler_lower _)) (euler_pos (slice_primes u Y)).le
      _ = _ := euler_split hy'
      _ ≤ _ := (euler_upper (show 2 ≤ Y by omega)).trans (by gcongr; linarith)
  have h' : euler R.primesLE ≤ exp 6 * ((A+p+5)*log (log x)) := by
    apply (euler_upper hR).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith
  apply (no_medium (a:=a) (u:=u) (Analytic.cutoff_bound hY) (filter_subset ..) hb
    (start_ge c hb') (fun _ h => (mem_filter.mp h).2)).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
    h' (euler_pos (primes_le _)).le (by positivity)).trans_eq
  unfold sieveFactor
  field_simp
  ring

lemma rough_scale (h : SizeData x D) {Y : ℕ} (hy : x ≤ Y) :
    1 ≤ (Y:ℝ)/log x ∧ (Y:ℝ)/log x ≤ Y*log (log x)/log x := by
  rw [le_div_iff₀ h.log_pos,one_mul]
  exact ⟨(log_le_self h.x_pos.le).trans hy,
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) h.logs₂) h.log_pos.le⟩

theorem leftover_bound (hA : 1 ≤ A) (hp : ν+2 ≤ p) (hx : x = log N) (c : Cutoff p x)
    (hl : 400 ≤ log x) (h : SizeData x D) (ht : TiltBound x)
    (hz : 4*log (log x) ≤ coverLogZ x) (hN : Condition A ν N) :
    ((leftover N D (coverZ x) (cut p x)).card:ℝ) ≤
      loss A p * (D*log (log x)/log x) := by
  let Y := 6*D+1
  let t := boundary x
  let u := cut p x
  let R := start A p x
  have hx₀ := h.x_pos
  have hl₀ := h.log_pos
  have hl₁ := h.logs₂
  have hl₂ : 0 < log (log x) := by linarith
  have h₀ : 1 < x := by linarith only [hl,log_le_self hx₀.le]
  have hD := h.pos
  have hy : x ≤ Y := h.low.trans (Nat.cast_le.mpr (by unfold Y; omega))
  have hY : 256 ≤ Y := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith [log_le_self hx₀.le]
  have hu : u ≤ Y := Nat.cast_le.mp (c.small.trans hy)
  have hR : (Y:ℝ) ≤ 7*D := by exact_mod_cast (show Y ≤ 7*D by unfold Y; omega)
  have hY' : (Y:ℝ) ≤ 7*x*log x^2 := hR.trans (by rw [mul_assoc]; gcongr; exact h.high)
  obtain ⟨h256,hz₂,_⟩ := Analytic.z_parameters h hz
  have hz₀ := boundary_ge h
  have hlarge : 256 ≤ t := h256.trans hz₀
  have ht₀ : 0 < t := by omega
  have ht₂ : log x ^ 2 ≤ t := hz₂.trans (Nat.cast_le.mpr hz₀)
  have ht₁ : log x ≤ t := (le_self_pow₀ (by linarith only [hl] : 1 ≤ log x) (by decide : 2 ≠ (0:ℕ))).trans ht₂
  have huv : u ≤ ⌊Sharp.cost ν x⌋₊ := Nat.floor_mono
    (by linarith [cost_large hp hx₀ hl hl₁,c.positive] : Sharp.step p x ≤ Sharp.cost ν x)
  unfold Condition at hN
  rw [←hx] at hN
  obtain ⟨a,b,hc,hb,hb',ha,herr⟩ := hN
  let Z : ℝ := Y * log (log x) / log x
  obtain ⟨hsmall,hz'⟩ := rough_scale h hy
  have hmiss : ((multiples Y a b (misses a b N t u)).card:ℝ) ≤ 2*A*Z := by
    apply (misses_bound hc huv hu).trans
    apply (mul_le_mul_of_nonneg_left herr (by positivity : (0:ℝ) ≤ 2*Y)).trans_eq
    unfold Z; ring
  have hpinned : ((multiples Y a b (reserved D t u)).card:ℝ) ≤ 8*Z := by
    have hq : 2*log D/t ≤ 4/log x := by
      apply le_trans (b:=2*(2*log x)/log x^2)
      · gcongr; exact h.log_D
      exact le_of_eq (by field_simp; ring)
    apply (reserved_bound hc hD ht₀ hu).trans
    apply (mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ 2*Y)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hz' (by norm_num : (0:ℝ) ≤ 8))
    exact le_of_eq (by ring)
  have hshort : ((short Y a b t).card:ℝ) ≤ 3*Z := by
    apply (short_terms (a:=a) (x:=(Y:ℝ)/t) hb (by positivity)
      (fun _ h => (mem_filter.mp h).2)).trans
    have he := div_le_div_of_nonneg_left (Nat.cast_nonneg Y) hl₀ ht₁
    unfold Z; linarith only [hsmall,hz',he]
  have hsmooth : ((friable Y a b t).card:ℝ) ≤ 2*Z := by
    apply (smooth_count hc hy h₀ (show 2 ≤ t by omega) (Nat.floor_le (exp_pos _).le)
      (tilt_small h).1 (tilt_small h).2 ht (filter_subset ..) (fun _ hm => (mem_filter.mp hm).2)).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hz' (by norm_num)
  have hsift : ((sifted Y a b R u).card:ℝ) ≤ sieveFactor A p * Z :=
    sifted_bound hA c hl₁ hy hY hb hb' a
  have hsub := classify (N:=N) (u:=u) hc (show 6*D < Y from Nat.lt_succ_self _)
    hz₀ ht₀ (size_bound hA c hb' ha hY')
  have hcard := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _)) _))
  apply (Nat.cast_le.mpr hcard).trans
  simp only [Nat.cast_add]
  apply (add_le_add (add_le_add (add_le_add (add_le_add hmiss hpinned) hshort) hsmooth) hsift).trans
  have hZ : Z ≤ 7 * (D*log (log x)/log x) := by
    unfold Z
    rw [←mul_div_assoc,←mul_assoc]
    gcongr
  have hpos : 0 ≤ 2*A+13+sieveFactor A p := by
    have : 0 < A := by linarith
    unfold sieveFactor; positivity
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left hZ hpos]

end
end Goldbach.Progression
