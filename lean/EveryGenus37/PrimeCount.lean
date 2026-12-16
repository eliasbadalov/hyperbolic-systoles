import Density.Bands
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central

open Density.Primes Finset
namespace EveryGenus37

/-- The lower bound is on the cardinality, never a prime-list computation. -/
theorem primes_under {b n : ℕ} (hn : 4 ≤ n) (he : 2*n = 2^b) :
    2^b < b * ((2^b : ℕ).primesLE.card + 1) := by
  let P := (2*n).primesLE
  let f (p : ℕ) := p ^ (Nat.centralBinom n).factorization p
  have prod : (∏ p ∈ P, f p) = Nat.centralBinom n := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_subset
    · intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
    · intro p hp h
      have hnp : ¬p.Prime := fun hpr => h (Nat.mem_primesLE.mpr
        ⟨Nat.le_of_lt_succ (mem_range.mp hp),hpr⟩)
      exact (congrArg (fun e : ℕ => p^e) (Nat.factorization_eq_zero_of_not_prime _ hnp)).trans (pow_zero _)
  have hc : Nat.centralBinom n ≤ (2*n)^P.card := by
    rw [← prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun p _ => Nat.pow_factorization_choose_le (by omega))
  have ub : (2:ℕ)^(2*n) < (2^b)^(P.card+1) := by
    calc
      _ = 4^n := by rw [pow_mul,show (2:ℕ)^2 = 4 by decide]
      _ < n * Nat.centralBinom n := Nat.four_pow_lt_mul_centralBinom n hn
      _ ≤ 2*n * (2*n)^P.card := Nat.mul_le_mul (by omega) hc
      _ = _ := by rw [pow_succ',he]
  rw [← pow_mul] at ub
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ub
  unfold P at h
  rwa [he] at h

theorem small_odd (b n : ℕ) (hn : 4 ≤ n) (he : 2*n = 2^b) :
    2^b < b * ((intervalPrimes 2 (2^b)).card + 2) := by
  have cut : (2:ℕ).primesLE.card ≤ 1 := by
    apply le_trans (b := ({2} : Finset ℕ).card) _ (by simp)
    apply card_le_card
    intro x hx
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hx
    exact mem_singleton.mpr (le_antisymm ha hb.two_le)
  apply lt_of_lt_of_le (primes_under hn he)
  apply Nat.mul_le_mul_left
  unfold intervalPrimes
  rw [card_sdiff_of_subset (Nat.primesLE_mono (by omega))]
  omega

theorem seed_counts :
    1168 < (intervalPrimes 2 (2^14)).card ∧
    2182 < (intervalPrimes 2 (2^15)).card ∧
    3000 ≤ (intervalPrimes 2 (2^16)).card := by
  have h := small_odd 14 8192 (by decide) (by decide)
  have h' := small_odd 15 16384 (by decide) (by decide)
  have h'' := small_odd 16 32768 (by decide) (by decide)
  omega

theorem seed_cap : (2^16 : ℕ).primesLE.card ≤ 32769 := by
  let f := fun p : ℕ => if p = 2 then 32768 else p/2
  have aux {p : ℕ} (hp : p ∈ (2^16 : ℕ).primesLE) :
      (p = 2 ∧ f p = 32768) ∨ (p = 2*f p + 1 ∧ f p < 32768) := by
    obtain ⟨hl,pr⟩ := Nat.mem_primesLE.mp hp
    unfold f
    rcases pr.eq_two_or_odd with h|h
    · left; simp [h]
    · right
      have h2 : p ≠ 2 := by omega
      simp only [h2,↓reduceIte]
      omega
  calc
    _ ≤ (range 32769).card := by
      apply card_le_card_of_injOn f
      · intro p hp
        exact mem_range.mpr (by have := aux hp; omega)
      · intro p hp q hq eq
        have := aux hp
        have := aux hq
        omega
    _ = _ := card_range _

def pool (b : ℕ) := intervalPrimes (2^16) (2^b)

theorem pool_lower (b n : ℕ) (hb : 16 ≤ b) (hn : 4 ≤ n) (he : 2*n = 2^b) :
    2^b < b * ((pool b).card + 32770) := by
  apply lt_of_lt_of_le (primes_under hn he)
  apply Nat.mul_le_mul_left
  unfold pool intervalPrimes
  rw [card_sdiff_of_subset (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) hb))]
  have := seed_cap
  omega

theorem pool_counts :
    1309400 < (pool 25).card ∧ 2548300 < (pool 26).card ∧ 4938000 < (pool 27).card := by
  have a := pool_lower 25 16777216 (by decide) (by decide) (by decide)
  have b := pool_lower 26 33554432 (by decide) (by decide) (by decide)
  have c := pool_lower 27 67108864 (by decide) (by decide) (by decide)
  omega

end EveryGenus37
