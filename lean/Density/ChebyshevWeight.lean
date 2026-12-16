import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

open Nat hiding log log_pos
open Finset Real Chebyshev
open ArithmeticFunction hiding log id
noncomputable section
namespace Density.Primes

def lf (n : ℕ) : ℝ := log n.factorial

theorem expand_lf {n m : ℕ} (hn : n ≤ m) :
    lf n = ∑ d ∈ Ioc 0 m, ((n/d : ℕ):ℝ) * Λ d := by
  have h (i : ℕ) (hi : i ∈ range n) :
      log ((i:ℝ)+1) = ∑ d ∈ Ioc 0 m, if d ∣ i+1 then Λ d else 0 := by
    have hi' : i+1 ≤ m := (mem_range.mp hi).trans_le hn
    have e : ((Ioc 0 m).filter (· ∣ i+1)) = (i+1).divisors := by
      ext d
      rw [mem_filter, mem_Ioc, mem_divisors]
      constructor
      · exact fun h => ⟨h.2, by omega⟩
      · intro h
        exact ⟨⟨pos_of_dvd_of_pos h.1 (by omega), (le_of_dvd (by omega) h.1).trans hi'⟩, h.1⟩
    rw [← sum_filter, e, vonMangoldt_sum, Nat.cast_add, Nat.cast_one]
  rw [lf, ← sum_log_add_one_eq_log_factorial, sum_congr rfl h, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_multiples]

def weight (q : ℕ) : ℝ :=
  (q:ℝ) + ((q/30:ℕ):ℝ) - ((q/2:ℕ):ℝ) - ((q/3:ℕ):ℝ) - ((q/5:ℕ):ℝ)

theorem weight_bounds (q : ℕ) : 0 ≤ weight q ∧ weight q ≤ 1 := by
  have h : q/2 + q/3 + q/5 ≤ q + q/30 ∧ q + q/30 ≤ q/2 + q/3 + q/5 + 1 := by
    omega
  have h₁ : ((q/2:ℕ):ℝ) + ↑(q/3:ℕ) + ↑(q/5:ℕ) ≤ (q:ℝ) + ↑(q/30:ℕ) := by exact_mod_cast h.1
  have h₂ : (q:ℝ) + ↑(q/30:ℕ) ≤ ↑(q/2:ℕ) + (↑(q/3:ℕ):ℝ) + ↑(q/5:ℕ) + 1 := by
    exact_mod_cast h.2
  unfold weight
  constructor <;> linarith

def score (m : ℕ) := lf (30*m) + lf m - lf (15*m) - lf (10*m) - lf (6*m)

theorem score_sum (m : ℕ) :
    score m = ∑ d ∈ Ioc 0 (30*m), weight (30*m/d) * Λ d := by
  have hd (d r : ℕ) : 30*m/d/r = (30*m/r)/d := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d, ← Nat.div_div_eq_div_mul]
  unfold score
  rw [expand_lf (le_refl (30*m)), expand_lf (show m ≤ 30*m by omega),
    expand_lf (show 15*m ≤ 30*m by omega), expand_lf (show 10*m ≤ 30*m by omega),
    expand_lf (show 6*m ≤ 30*m by omega), ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [weight, hd d 30, hd d 2, hd d 3, hd d 5,
    show 30*m/30 = m by omega, show 30*m/2 = 15*m by omega,
    show 30*m/3 = 10*m by omega, show 30*m/5 = 6*m by omega]
  ring

theorem score_sandwich (m : ℕ) :
    ψ (↑(30*m:ℕ)) - ψ (↑(5*m:ℕ)) ≤ score m ∧ score m ≤ ψ (↑(30*m:ℕ)) := by
  have small : ψ (↑(5*m:ℕ)) =
      ∑ d ∈ Ioc 0 (30*m), if d ≤ 5*m then Λ d else 0 := by
    rw [psi, Nat.floor_natCast, ← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  rw [small, score_sum, psi, Nat.floor_natCast, ← sum_sub_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    obtain ⟨hd0, hdm⟩ := mem_Ioc.mp hd
    split
    · rw [sub_self]
      exact mul_nonneg (weight_bounds _).1 vonMangoldt_nonneg
    · have hlo : 1 ≤ 30*m/d := Nat.le_div_iff_mul_le hd0 |>.mpr (by omega)
      have hhi : 30*m/d < 6 := (Nat.div_lt_iff_lt_mul hd0).mpr (by omega)
      have h : weight (30*m/d) = 1 := by
        generalize 30*m/d = q at *
        interval_cases q <;> norm_num [weight]
      rw [h, sub_zero, one_mul]
  · apply sum_le_sum
    intro d _
    exact mul_le_of_le_one_left vonMangoldt_nonneg (weight_bounds _).2

end Density.Primes
