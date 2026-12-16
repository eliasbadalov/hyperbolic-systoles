import Density.Simultaneous
import Density.Bands

open Finset Real Chebyshev
namespace Density.Primes
open scoped Classical

theorem auxiliary_count : 23000 ≤ (intervalPrimes (2^10) (2^20)).card := by
  let n : ℕ := 2^20
  have ht : (n:ℝ) = 2^20 := by unfold n; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hx : log ((n:ℝ)+1) ≤ 21 * log 2 := by
    have h := log_le_log (by positivity : (0:ℝ) < n+1)
      (by rw [ht]; norm_num : (n:ℝ)+1 ≤ 2^21)
    rwa [log_pow, Nat.cast_ofNat] at h
  have h := (psi_ge n).trans (psi_le_primeCounting_mul_log n)
  rw [← Nat.primesLE_card_eq_primeCounting, ht, log_pow, Nat.cast_ofNat] at h
  rw [ht] at hx
  have hπ : (24025:ℝ) ≤ n.primesLE.card := by
    apply (mul_le_mul_iff_left₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
    linarith only [h, hx, log_two_half]
  have hb : 24025 ≤ n.primesLE.card := by exact_mod_cast hπ
  have hsmall : (2^10:ℕ).primesLE.card ≤ 2^10+1 := by
    rw [Nat.primesLE_eq_filter_range]
    exact (card_filter_le _ _).trans_eq (card_range _)
  have hi : 2^10 ≤ n := by unfold n; decide
  unfold intervalPrimes
  rw [card_sdiff_of_subset (Nat.primesLE_mono hi)]
  change 23000 ≤ n.primesLE.card - (2^10:ℕ).primesLE.card
  omega

def band (i : ℕ) := intervalPrimes (2^(i+30)) (2^(i+31))

theorem band_mem {i p : ℕ} (hp : p ∈ band i) :
    p.Prime ∧ 2^(i+30) < p ∧ p < 2^(i+31) := interval_mem (by omega) hp

theorem band_size (i : ℕ) : (2:ℝ)^(i+30) < ((i:ℝ)+31) * (band i).card := by
  have h := band_count (i+31) (by omega)
  rw [show i+31-1 = i+30 by omega, Nat.cast_add, Nat.cast_ofNat] at h
  exact h

/-- Unconditional simultaneous supply. T supplies the auxiliary primes.
The integer a is deliberately *before* removal of square factors. -/
theorem raw_supply :
    ∃ (T : Finset ℕ) (t : ℕ), T.card = 23000 ∧
      (∀ q ∈ T, q.Prime ∧ 2^10 < q ∧ q < 2^20) ∧
      0 < t ∧ t < 2^27082 ∧ losses T t < 1000 ∧
      ∀ i < 13471, (49:ℝ)/100 * (band i).card ≤
        (passing (band i) (auxiliaryProduct T) t).card := by
  obtain ⟨T, hsub, hcard⟩ := exists_subset_card_eq auxiliary_count
  have ht (q : ℕ) (hq : q ∈ T) := interval_mem (by decide : 2 ≤ 20) (hsub hq)
  obtain ⟨t, hp, hlt, hl, h⟩ := simultaneous T hcard ht band
    (fun _ _ _ h => band_mem h) (fun i _ => band_size i)
  exact ⟨T, t, hcard, ht, hp, hlt, hl, h⟩

end Density.Primes
