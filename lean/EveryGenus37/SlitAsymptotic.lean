import EveryGenus37.SlitPairing
import EveryGenus37.BoundsCosts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
C12 asymptotic composition at the exact coefficient. At linear core areas at
least g, use A = B = C/g for any fixed C ≥ 1. The two-grid marginal estimate is no larger in
order than the product term because 3α/4 > 1. The slack 1/10000 is from B10.
-/

open MeasureTheory Set Real Filter
open scoped Topology

namespace EveryGenus37.Slit

open EveryGenus37.Bounds (alpha)

theorem budget_nonneg {L A B : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ budget L A B := by
  unfold budget
  positivity

theorem budget_log {x C : ℝ} (hC : 1 ≤ C) (hx : 1 ≤ x) :
    exp (x * (2 - alpha - 1 / 10000)) *
      budget (alpha * x + 1) (C * exp (-x)) (C * exp (-x)) ≤
    (112 * C ^ 2 * exp 3) * (x ^ 3 * exp (-(1 / 10000) * x)) := by
  let L := alpha * x + 1
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 ≤ L := by unfold L alpha; positivity
  have hL' : L + 4 ≤ 7 * x := by unfold L alpha; linarith
  have hM : (count (L / 2) : ℝ) ≤ 4 * x := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ L / 2 by positivity)
    rw [count, Nat.cast_add, Nat.cast_one]
    unfold L alpha at hc ⊢
    linarith
  have hm : exp (-x) * exp (L / 4 + 1) ≤ exp (L + 2 - 2 * x) := by
    rw [← exp_add, exp_le_exp]
    unfold L alpha
    linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hm' : C * exp (-x) * exp (L / 4 + 1) ≤ C ^ 2 * exp (L + 2 - 2 * x) := by
    rw [mul_assoc]
    exact mul_le_mul (by nlinarith : C ≤ C ^ 2) hm (by positivity) (sq_nonneg _)
  have hp : C * exp (-x) * (C * exp (-x)) * (L + 2) * exp (L + 2) =
      (L + 2) * (C ^ 2 * exp (L + 2 - 2 * x)) := by
    rw [show L + 2 - 2 * x = -x + -x + (L + 2) by ring, exp_add (-x + -x), exp_add (-x)]
    ring
  have hb : budget L (C * exp (-x)) (C * exp (-x)) ≤
      (4 * x) ^ 2 * (7 * x * (C ^ 2 * exp (L + 2 - 2 * x))) := by
    unfold budget
    rw [hp]
    refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hM _) ?_ (by positivity)
      (by positivity)
    exact le_trans (show _ ≤ (L + 4) * (C ^ 2 * exp (L + 2 - 2 * x)) by linarith only [hm'])
      (mul_le_mul_of_nonneg_right hL' (by positivity))
  have eq : exp (x * (2 - alpha - 1 / 10000)) * exp (L + 2 - 2 * x) =
      exp 3 * exp (-(1 / 10000) * x) := by
    rw [← exp_add, ← exp_add]
    unfold L
    ring_nf
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq ?_
  calc
    _ = 112 * C ^ 2 * x ^ 3 * (exp (x * (2 - alpha - 1 / 10000)) * exp (L + 2 - 2 * x)) := by ring
    _ = _ := by rw [eq]; ring

theorem eventually_budget {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ g : ℝ in atTop, 0 < g ∧ 0 ≤ alpha * log g + 1 ∧
      ∀ r : ℕ, (r : ℝ) ≤ g ^ (2 - alpha - 1 / 10000) →
        r * budget (alpha * log g + 1) (C / g) (C / g) < 1 := by
  have ht : Tendsto (fun x : ℝ => (112 * C ^ 2 * exp 3) * (x ^ 3 * exp (-(1 / 10000) * x)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((3 : ℕ) : ℝ) (1 / 10000) (by norm_num)).const_mul (112 * C ^ 2 * exp 3)
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), tendsto_log_atTop.eventually
      (ht.eventually (gt_mem_nhds zero_lt_one))] with g hg hx h
  have hL : 0 ≤ alpha * log g + 1 := by unfold alpha; linarith
  refine ⟨hg, hL, ?_⟩
  intro r hr
  have hC0 := zero_le_one.trans hC
  refine (mul_le_mul_of_nonneg_right hr (budget_nonneg hL (by positivity) (by positivity))).trans_lt ?_
  rw [rpow_def_of_pos hg, show C / g = C * exp (-log g) by rw [exp_neg, exp_log hg, div_eq_mul_inv]]
  exact (budget_log hC hx).trans_lt h

/-- For all sufficiently large integer genera the only sampling inputs are
unit speed (as an upper bound) and the fixed-time radial estimate on each
core. No independence is required between different times of one path.
The directions are labels for the supplied sample paths, so embeddedness
or other properties valid for every sample are retained. -/
theorem eventually_placement {C : ℝ} (hC : 1 ≤ C) {X Y Ω Ψ : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Ω] [MeasurableSpace Ψ] :
    ∀ᶠ g : ℕ in atTop, ∀ (μ : Measure Ω) (ν : Measure Ψ),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    ∀ (a : Ω → ℝ → X) (b : Ψ → ℝ → Y) (r : ℕ),
    (r : ℝ) ≤ (g : ℝ) ^ (2 - alpha - 1 / 10000) →
    Short ((alpha * log g + 1) / 2) a → Short ((alpha * log g + 1) / 2) b →
    BallLaw μ (alpha * log g + 1) a (C / g) →
    BallLaw ν (alpha * log g + 1) b (C / g) →
    ∃ f : Fin (r + 1) → Ω × Ψ, Pairwise fun i j =>
      Separated (alpha * log g + 1) (fun p : Ω × Ψ => a p.1) (fun p => b p.2) (f i) (f j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_budget hC)] with g h
  intro μ ν hμ hν a b r hr ha hb ua ub
  have hC0 := zero_le_one.trans hC
  exact placement_from_balls h.2.1 (by positivity) (by positivity) ha hb ua ub r (h.2.2 _ hr)

end EveryGenus37.Slit

