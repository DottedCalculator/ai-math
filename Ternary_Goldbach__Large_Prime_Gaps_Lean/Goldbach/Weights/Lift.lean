import Goldbach.Weights.Law

/-! # Compatibility of completed averages at different periods -/
namespace Goldbach.Weights.Law
open Finset
noncomputable section

variable {m n p : ℕ} {L : Line}

lemma prime_card_pos (w : Law) (hp : p.Prime) : 0 < (w.region p).card := by
  have := hp.two_le
  rcases w.region_prime_card hp with h|h <;> omega

lemma repeat_sum (w : Law) (hd : p ∣ m)
    (f : ℕ → ℂ) (hf : ∀ a b, a ≡ b [MOD m] → f a = f b) :
    ∑ t ∈ w.region (m*p), f t = (∑ t ∈ w.region m, f t) * (p:ℂ) := by
  simp only [region,sum_filter]
  rw [blocks,sum_mul]
  apply sum_congr rfl
  intro i _
  have hac (t : ℕ) : w.accepts (m*p) t ↔ w.accepts m t := by
    rw [w.accepts_mul]
    refine and_iff_left_of_imp ?_
    cases w with
    | ordinary => exact id
    | prime L _ => exact fun h => Nat.Coprime.of_dvd_left hd h
  have he : ∀ j, i + m*j ≡ i [MOD m] :=
    fun j => Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have hconst (j : ℕ) : (if w.accepts (m*p) (i+m*j) then f (i+m*j) else 0) =
      if w.accepts m i then f i else 0 := by
    simp only [hac,w.accepts_congr (he j),hf _ _ (he j)]
  simp_rw [hconst]
  rw [sum_const,nsmul_eq_mul,card_range,mul_comm]

lemma repeat_card (w : Law) (hd : p ∣ m) :
    (w.region (m*p)).card = (w.region m).card * p := by
  have h := w.repeat_sum hd (fun _ => 1) (by simp)
  simp only [w.region_mass] at h
  exact_mod_cast h

lemma card_step (w : Law) (hp : p.Prime) (m : ℕ) :
    (w.region (m*p)).card = (w.region m).card *
      (if p ∣ m then p else (w.region p).card) := by
  split
  · next h => exact w.repeat_card h
  next h => exact w.region_mul (hp.coprime_iff_not_dvd.mpr h) hp.pos

lemma by_primes {P : ℕ → Prop} (h1 : P 1)
    (hs : ∀ m p : ℕ, 0 < m → p.Prime → P m → P (m*p)) (n : ℕ) (hn : 0 < n) :
    P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · simpa [h]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hl := Nat.div_lt_self hn hp.one_lt
    simpa only [Nat.div_mul_cancel hd] using hs (n/p) p hm hp (ih _ hl hm)

lemma card_pos (w : Law) (hn : 0 < n) : 0 < (w.region n).card := by
  apply by_primes (P:=fun m => 0 < (w.region m).card) _ _ n hn
  · simp [region_one]
  intro m p _ hp h
  rw [card_step _ hp]
  exact Nat.mul_pos h (by split; exact hp.pos; exact w.prime_card_pos hp)

lemma card_totient (h : L.A.Coprime L.Q) (hn : 0 < n) :
    L.Q.totient * ((prime L h).region n).card = (L.Q*n).totient := by
  apply by_primes (P:=fun n => L.Q.totient * ((prime L h).region n).card = (L.Q*n).totient)
    _ _ n hn
  · simp [region_one]
  intro m p _ hp ih
  rw [card_step _ hp,←mul_assoc,ih,←mul_assoc]
  by_cases hd : p ∣ L.Q*m
  · rw [mul_comm (L.Q*m) p,Nat.totient_mul_of_prime_of_dvd hp hd,mul_comm p]
    by_cases hpm : p ∣ m
    · rw [ite_eq_left hpm]
    have hpq := (hp.dvd_mul.mp hd).resolve_right hpm
    rw [ite_eq_right hpm,region_full L h hpq,card_range]
  have hpm : ¬ p ∣ m := fun hh => hd (dvd_mul_of_dvd_right hh _)
  have hpq : ¬ p ∣ L.Q := fun hh => hd (dvd_mul_of_dvd_left hh _)
  obtain ⟨a,ha,he⟩ := region_prime L h hp hpq
  rw [ite_eq_right hpm,he,card_erase_of_mem (mem_range.mpr ha),card_range,
    Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hd).symm,Nat.totient_prime hp]

lemma prime_mean (h : L.A.Coprime L.Q) {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) :
    (prime L h).mean n f =
      (L.Q.totient:ℂ) / (L.Q*n).totient *
      ∑ i ∈ range n, if n.Coprime (L.val i) then f i else 0 := by
  have ht : (L.Q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr L.pos).ne'
  rw [mean,← card_totient h hn,Nat.cast_mul]
  conv_rhs => rw [div_mul_eq_div_div, div_self ht,one_div,inv_mul_eq_div]
  rw [region,sum_filter]
  congr

lemma mean_prime_lift (w : Law) (hp : p.Prime)
    (f : ℕ → ℂ) (hf : ∀ a b, a ≡ b [MOD m] → f a = f b) :
    w.mean (m*p) f = w.mean m f := by
  by_cases hd : p ∣ m
  · rw [mean,repeat_sum w hd f hf, repeat_card w hd,Nat.cast_mul,
      mul_div_mul_right _ _ (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0)]
    rfl
  have hpp : ((w.region p).card:ℂ) ≠ 0 := by exact_mod_cast (w.prime_card_pos hp).ne'
  have h1 : w.mean p (fun _ => 1) = 1 := by rw [mean,w.region_mass,div_self hpp]
  simpa only [mul_one,h1] using
    w.product_mean (hp.coprime_iff_not_dvd.mpr hd) hp.pos f (fun _ => 1) hf (by simp)

lemma mean_lift (w : Law) (hn : 0 < n) (hd : m ∣ n)
    (f : ℕ → ℂ) (hf : ∀ a b, a ≡ b [MOD m] → f a = f b) :
    w.mean n f = w.mean m f := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  apply by_primes (P:=fun j => w.mean (m*j) f = w.mean m f) _ _ k hk
  · rw [mul_one]
  intro j p _ hp h
  rw [←mul_assoc,w.mean_prime_lift hp f (fun a b h => hf a b (h.of_dvd (dvd_mul_right _ _)))]
  exact h

end
end Goldbach.Weights.Law
