import EveryGenus37.Ledger
import EveryGenus37.BoundsReal
import Mathlib.Data.Nat.GCD.BigOperators

open Finset Real
namespace EveryGenus37
open Bounds

/-- In the lcm, keep only the primary prime of each deletion. -/
theorem primary_dvd {k : ℕ} {p e U : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (div : ∀ i, p i ^ e i ∣ U i) :
    (∏ i, p i ^ e i) ∣ univ.lcm U := by
  suffices h : ∀ S : Finset (Fin k), (∏ i ∈ S, p i ^ e i) ∣ univ.lcm U from h _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_prod_right_iff.mpr ?_)
      ((div i).trans (Finset.dvd_lcm (mem_univ i))) ih
    intro j hj
    exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (inj.ne (by rintro rfl; contradiction))

noncomputable def weight (p : ℕ) : ℝ := log p / log 2

theorem log_weight (p : ℕ) : weight p * log 2 = log p :=
  div_mul_cancel₀ _ logTwo.ne'

theorem prod_log {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, 0 < p i) (e : Fin k → ℕ) :
    log ((∏ i, p i ^ e i : ℕ) : ℝ) = (∑ i, (e i : ℝ) * weight (p i)) * log 2 := by
  rw [Nat.cast_prod,Real.log_prod (fun i _ => by have := hp i; positivity),sum_mul]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_pow,Real.log_pow,mul_assoc,log_weight]

theorem gcd_bits {k n A : ℕ} {B U p e : Fin k → ℕ} (hn : 0 < n)
    (ha : 0 < A) (factor : ∀ i, B i * U i = A) (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (he : ∀ i, 1 ≤ e i)
    (div : ∀ i, p i ^ (n * (3 * e i - 2)) ∣ U i) :
    bits n (common A B) ≤ bits n A -
      (3 * (∑ i, (e i : ℝ) * weight (p i)) - 2 * ∑ i, weight (p i)) := by
  let b := fun i => n * (3 * e i - 2)
  let D := ∏ i, p i ^ b i
  have h : common A B * D ≤ A := Nat.le_of_dvd ha (by
    calc
      _ ∣ common A B * univ.lcm U := Nat.mul_dvd_mul (dvd_refl _) (primary_dvd hp inj div)
      _ = A := common_lcm ha factor)
  have hd : 0 < D := prod_pos (fun i _ => pow_pos (hp i).pos _)
  have hh : 0 < common A B := Nat.gcd_pos_of_pos_left _ ha
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (common A B : ℝ) * D)
    (show (common A B : ℝ) * D ≤ A by exact_mod_cast h)
  rw [Real.log_mul (by positivity) (by positivity),show D = ∏ i, p i ^ b i from rfl,
    prod_log (fun i => (hp i).pos) b] at hl
  have eq : ∑ i, (b i : ℝ) * weight (p i) =
      n * (3 * (∑ i, (e i : ℝ) * weight (p i)) - 2 * ∑ i, weight (p i)) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := he i
    unfold b
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [eq] at hl
  rw [le_sub_iff_add_le,← mul_le_mul_iff_left₀ (units hn),add_mul,
    units_cancel hn,units_cancel hn]
  linarith

end EveryGenus37
