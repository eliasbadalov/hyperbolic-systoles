import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
namespace Density.Average

theorem binary_divisor (e : ℕ) : (e+1)^8 ≤ 2^40 * 2^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases h : e < 16
    · exact (Nat.pow_le_pow_left (show e+1+1 ≤ 17 by omega) 8).trans
        ((by decide : 17^8 ≤ (2:ℕ)^40).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    have hl : 16*(e+1+1) ≤ 17*(e+1) := by omega
    have hp := Nat.pow_le_pow_left hl 8
    rw [mul_pow,mul_pow] at hp
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (16:ℕ)^8)
    calc
      _ ≤ _ := hp
      _ ≤ 16^8 * 2 * (2^40 * 2^e) := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [pow_succ 2 e]; ring

theorem prime_divisor (p e : ℕ) (hp : p.Prime) :
    (e+1)^8 ≤ (if p < 256 then 2^40 else 1) * p^e := by
  split
  · exact (binary_divisor e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le e))
  · rename_i h
    rw [one_mul]
    refine (Nat.pow_le_pow_left (show e+1 ≤ 2^e from Nat.lt_two_pow_self) 8).trans ?_
    rw [← pow_mul,mul_comm e,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt h) e

set_option exponentiation.threshold 11000 in
theorem nat_divisor_bound {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card^8 ≤ (2:ℕ)^10240 * n := by
  have hp := prod_le_prod₀ (s := n.primeFactors)
    (fun i _ => Nat.zero_le ((n.factorization i + 1)^8))
    (fun i h => prime_divisor i (n.factorization i) (Nat.prime_of_mem_primeFactors h))
  rw [prod_pow,← Nat.card_divisors hn,prod_mul_distrib,← prod_filter,prod_const] at hp
  have he : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hc : (n.primeFactors.filter (· < 256)).card ≤ 256 := by
    refine le_trans (card_le_card (t := range 256) fun _ h => mem_range.mpr (mem_filter.mp h).2)
      (card_range _).le
  rw [he,← pow_mul] at hp
  exact hp.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

end Density.Average
