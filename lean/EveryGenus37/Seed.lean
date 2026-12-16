import EveryGenus37.PrimeCount
import Density.Base

open Density.Primes Finset
namespace EveryGenus37

theorem interval_mono {a b c : ℕ} (h : b ≤ c) :
    intervalPrimes a b ⊆ intervalPrimes a c :=
  fun _ hp => mem_sdiff.mpr ⟨Nat.primesLE_mono h (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩

private theorem block_prod {S : Finset ℕ} {b : ℕ} (h : ∀ p ∈ S, p ≤ 2^b) :
    auxiliaryProduct S ≤ 2^(b*S.card) := by
  unfold auxiliaryProduct
  rw [pow_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) h

set_option exponentiation.threshold 50000 in
theorem choose_seed_at {m : ℕ} (hl : 2182 ≤ m) (hu : m ≤ 3025) :
    ∃ T : Finset ℕ, T.card = m ∧ T ⊆ intervalPrimes 2 (2^16) ∧
      auxiliaryProduct T ≤ 2^(16*m-3970) := by
  obtain ⟨h₁,h₂,h₃⟩ := seed_counts
  have h₀ := small_odd 13 4096 (by decide) (by decide)
  have h₄' := small_odd 16 32768 (by decide) (by decide)
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq
    (show 620 ≤ (intervalPrimes 2 (2^13)).card by omega)
  obtain ⟨R,hqr,hR,hr⟩ := exists_subsuperset_card_eq
    (hQ.trans (interval_mono (show 2^13 ≤ (2:ℕ)^14 by decide))) (by omega : Q.card ≤ 1168) h₁.le
  obtain ⟨S,hrs,hS,hs⟩ := exists_subsuperset_card_eq
    (hR.trans (interval_mono (show 2^14 ≤ (2:ℕ)^15 by decide))) (by omega : R.card ≤ 2182) h₂.le
  obtain ⟨T,hst,hT,ht⟩ := exists_subsuperset_card_eq
    (hS.trans (interval_mono (show 2^15 ≤ (2:ℕ)^16 by decide))) (by omega : S.card ≤ m) (by omega)
  refine ⟨T,ht,hT,?_⟩
  have h₀' := block_prod (b := 13) (S := Q)
    (fun p h => (interval_mem (by decide : 2 ≤ 13) (hQ h)).2.2.le)
  have h₄ := block_prod (b := 14) (S := R \ Q)
    (fun p h => (interval_mem (by decide : 2 ≤ 14) (hR (mem_sdiff.mp h).1)).2.2.le)
  have h₅ := block_prod (b := 15) (S := S \ R)
    (fun p h => (interval_mem (by decide : 2 ≤ 15) (hS (mem_sdiff.mp h).1)).2.2.le)
  have h₆ := block_prod (b := 16) (S := T \ S)
    (fun p h => (interval_mem (by decide : 2 ≤ 16) (hT (mem_sdiff.mp h).1)).2.2.le)
  have hp := Nat.mul_le_mul h₆ (Nat.mul_le_mul h₅ (Nat.mul_le_mul h₄ h₀'))
  unfold auxiliaryProduct at hp
  rw [prod_sdiff hqr,prod_sdiff hrs,prod_sdiff hst,card_sdiff_of_subset hst,card_sdiff_of_subset hrs,
    card_sdiff_of_subset hqr,hq,hr,hs,ht,← pow_add,← pow_add,← pow_add] at hp
  exact hp.trans (Nat.pow_le_pow_right (by decide) (by omega))

set_option exponentiation.threshold 50000 in
theorem choose_seed :
    ∃ T : Finset ℕ, T.card = 3000 ∧ T ⊆ intervalPrimes 2 (2^16) ∧
      auxiliaryProduct T ≤ 2^44650 := by
  obtain ⟨T,ht,h,hp⟩ := choose_seed_at (m := 3000) (by decide) (by decide)
  exact ⟨T,ht,h,hp.trans (Nat.pow_le_pow_right (by decide) (by decide))⟩

theorem few_lost {T : Finset ℕ} {u : ℕ} (hT : ∀ p ∈ T, p.Prime) (hu : 0 < u) (h : u < 2^80) :
    (T.filter (fun p => p ∣ u)).card < 80 := by
  let S := T.filter (fun p => p ∣ u)
  have hs : S ⊆ u.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hT p (mem_filter.mp hp).1,(mem_filter.mp hp).2,hu.ne'⟩
  have hd : (∏ p ∈ S, p) ∣ u := (prod_dvd_prod_of_subset S u.primeFactors (fun p => p) hs).trans
    (Nat.prod_primeFactors_dvd u)
  have ha : 2^S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by decide)
      (fun p hp => (hT p (mem_filter.mp hp).1).two_le)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((ha.trans (Nat.le_of_dvd hu hd)).trans_lt h)

private theorem penalty_cap {T : Finset ℕ} (ht : T ⊆ intervalPrimes 2 (2^16))
    (b : ℕ) (hb : 25 ≤ b) (hb' : b ≤ 27) (hn : 1309400 < (pool b).card) :
    ∑ t ∈ range (2^80), penalty (pool b) (auxiliaryProduct T) t < (2:ℝ)^80 / 4 := by
  have ix {p} (hp : p ∈ pool b) := interval_mem (by omega : 2 ≤ b) hp
  have good (p : ℕ) (hp : p ∈ pool b) : p.Prime ∧ 2 < p ∧ ¬ p ∣ auxiliaryProduct T := by
    obtain ⟨pp,hl,_⟩ := ix hp
    refine ⟨pp,by omega,?_⟩
    intro hd
    obtain ⟨q,hq,h⟩ := (pp.prime.dvd_finsetProd_iff (fun x => x)).mp hd
    obtain ⟨pr,_,hu⟩ := interval_mem (by decide : 2 ≤ 16) (ht hq)
    exact Nat.not_dvd_of_pos_of_lt pr.pos (hu.trans hl) h
  have ub (p : ℕ) (hp : p ∈ pool b) : p ≤ 2^27 :=
    (ix hp).2.2.le.trans (Nat.pow_le_pow_right (by decide) hb')
  have mul (p : ℕ) (hp : p ∈ pool b) (q : ℕ) (hq : q ∈ pool b) :
      (p:ℝ)*q ≤ 2^54 := by
    have h := Nat.mul_le_mul (ub p hp) (ub q hq)
    rw [← pow_add] at h
    exact_mod_cast h
  apply lt_of_le_of_lt (penalty_sum (pool b) (auxiliaryProduct T) (2^80) (2^54)
    (card_pos.mp (by omega)) (by positivity) good mul)
  push_cast
  have low : (1309400:ℝ) < (pool b).card := by exact_mod_cast hn
  have div := div_le_div_of_nonneg_left (by positivity : 0 ≤ (2:ℝ)^80) (by norm_num) low.le
  linarith

theorem simultaneous_seed {T : Finset ℕ} (ht : T ⊆ intervalPrimes 2 (2^16)) :
    ∃ u : ℕ, 0 < u ∧ u < 2^80 ∧
      600000 ≤ (passing (pool 25) (auxiliaryProduct T) u).card ∧
      1100000 ≤ (passing (pool 26) (auxiliaryProduct T) u).card ∧
      2097154 ≤ (passing (pool 27) (auxiliaryProduct T) u).card := by
  let P := auxiliaryProduct T
  let E (b t : ℕ) := penalty (pool b) P t
  obtain ⟨h₁,h₂,h₃⟩ := pool_counts
  have bound (b : ℕ) (hb : 25 ≤ b) (hb' : b ≤ 27) (hn : 1309400 < (pool b).card) :
      ∑ t ∈ range (2^80), E b t < (2:ℝ)^80/4 := penalty_cap ht b hb hb' hn
  have step : ∃ u ∈ range (2^80), E 25 u + E 26 u + E 27 u < 1 := by
    by_contra! h
    have hsum := sum_le_sum h
    rw [sum_const,card_range,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib] at hsum
    push_cast at hsum
    linarith [bound 25 le_rfl (by decide) h₁,
      bound 26 (by decide) (by decide) (by omega),bound 27 (by decide) le_rfl (by omega)]
  obtain ⟨u,hu,he⟩ := step
  have nonneg (b : ℕ) : 0 ≤ E b u := by unfold E penalty; positivity
  have pass (b n : ℕ) (hb : 25 ≤ b) (hn : 100*n ≤ 49*(pool b).card)
      (hn' : 0 < (pool b).card) (he' : E b u < 1) : n ≤ (passing (pool b) P u).card := by
    have hμ := enough_of_penalty (pool b) P u (card_pos.mp hn') (fun p hp => by
      have := (interval_mem (by omega : 2 ≤ b) hp).2.1
      omega) he'
    have hcast : 100*(n:ℝ) ≤ 49*(pool b).card := by exact_mod_cast hn
    exact_mod_cast (show (n:ℝ) ≤ (passing (pool b) P u).card by linarith)
  have h25 := pass 25 600000 le_rfl (by omega) (by omega) (by linarith [nonneg 26,nonneg 27])
  refine ⟨u,?_,mem_range.mp hu,h25,
    pass 26 1100000 (by decide) (by omega) (by omega) (by linarith [nonneg 25,nonneg 27]),
    pass 27 2097154 (by decide) (by omega) (by omega) (by linarith [nonneg 25,nonneg 26])⟩
  by_contra! hz
  have heq : passing (pool 25) P u = ∅ := by
    ext p
    simp [passing,Nat.eq_zero_of_le_zero hz]
  rw [heq,card_empty] at h25
  omega

end EveryGenus37
