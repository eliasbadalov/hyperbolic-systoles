import EveryGenus37.BoundsCosts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

/-! Real-variable translation of the cost and length bounds, and the choice
of a sufficiently high dyadic level for every sufficiently large genus. -/
noncomputable section
namespace EveryGenus37.Bounds
open Filter Real

def bits (n : ℕ) (x : ℝ) : ℝ := log x / (n * log 2)
def level (n : ℕ) (g : ℝ) : ℝ := alpha * bits n g / 4

theorem logTwo : 0 < log 2 := log_pos (by norm_num)
theorem units {n : ℕ} (hn : 0 < n) : 0 < (n : ℝ) * log 2 :=
  mul_pos (by exact_mod_cast hn) logTwo

theorem units_cancel {n : ℕ} (hn : 0 < n) (x : ℝ) :
    bits n x * (n * log 2) = log x := div_mul_cancel₀ _ (units hn).ne'

theorem scale_level (n : ℕ) (g : ℝ) :
    (3 - kappa) * level n g = bits n g := by
  unfold level
  rw [← mul_div_assoc, ← mul_assoc, scale]
  ring

theorem gcd_scale (n : ℕ) (g : ℝ) :
    gcdGoal (level n g) = (2 - alpha) * bits n g - 200000 := by
  unfold gcdGoal
  have h : alpha * bits n g = 4 * level n g := by unfold level; ring
  linarith only [h, scale_level n g]

theorem choose_dyadic (m : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∃ j : ℕ, m ≤ j ∧
      28300000 ≤ level (2 ^ j) g ∧ level (2 ^ j) g < 56600000 := by
  let D := 4 * log 2 * 28300000
  have hd : 0 < D := by unfold D; have := logTwo; positivity
  have ha : 0 < alpha := by norm_num [alpha]
  have tg : Tendsto (fun g : ℕ => log (g : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tg.eventually (eventually_ge_atTop ((2 : ℝ) ^ (m+1) * D / alpha))]
    with g hg
  let x := alpha * log g / D
  have big : (2 : ℝ) ^ (m+1) ≤ x := by
    apply (le_div_iff₀ hd).2
    rw [mul_comm alpha]
    exact (div_le_iff₀ ha).1 hg
  have one : 1 ≤ x := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans big
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near one (by norm_num : (1 : ℝ) < 2)
  have hmj := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (big.trans hj'.le)
  refine ⟨j, by omega, ?_⟩
  have hj0 : (0 : ℝ) < 2 ^ j := by positivity
  have eq : level (2 ^ j) g = x * 28300000 / (2 : ℝ) ^ j := by
    unfold level bits x D
    push_cast
    have h := logTwo
    field_simp
  rw [eq, le_div_iff₀ hj0, div_lt_iff₀ hj0]
  rw [pow_succ] at hj'
  constructor <;> linarith only [hj, hj']

theorem archimedean :
    5 ≤ log (4 * π ^ 2) / log 2 ∧ log (4 * π ^ 2) / log 2 ≤ 6 := by
  have l : (2 : ℝ) ^ 5 ≤ 4 * π ^ 2 := by nlinarith [pi_gt_three]
  have u : 4 * π ^ 2 ≤ (2 : ℝ) ^ 6 := by nlinarith [pi_le_four, pi_pos]
  have a := log_le_log (by norm_num) l
  have b := log_le_log (by positivity) u
  rw [log_pow] at a b
  rw [le_div_iff₀ logTwo, div_le_iff₀ logTwo]
  norm_num at a b
  exact ⟨a, b⟩

/-- A fixed positive reserve factor contributes at most one normalized bit
eventually. The threshold is allowed to depend on the entire factor. -/
theorem fixed_charge (C : ℝ) (h : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ bits n C ∧ bits n C ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (log C / log 2))]
    with n hn hc
  refine ⟨div_nonneg (log_nonneg h) (units hn).le, ?_⟩
  unfold bits
  rw [div_le_iff₀ (units hn), one_mul]
  exact (div_le_iff₀ logTwo).mp hc

theorem cost_translation {n : ℕ} {g A B G : ℝ}
    (hn : 0 < n) (hg : 0 < g) (ha : 0 < A) (hb : 0 < B) (hh : 0 < G)
    (low : 99 / 100 * ((3 - kappa) * level n g) ≤ bits n B)
    (del : bits n B ≤ bits n A)
    (high : bits n A ≤ (3 - kappa) * level n g - 5000)
    (gcd : bits n G ≤ gcdGoal (level n g)) :
    g ^ ((99 : ℝ) / 100) ≤ B ∧ B ≤ A ∧
    A ≤ g * (2 : ℝ) ^ (-(5000 : ℝ) * n) ∧
    G ≤ g ^ (2 - alpha) * (2 : ℝ) ^ (-(200000 : ℝ) * n) := by
  rw [scale_level] at low high
  rw [gcd_scale] at gcd
  have du := units hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (log_le_log_iff (by positivity) hb).mp
    rw [log_rpow hg]
    have a := mul_le_mul_of_nonneg_right low du.le
    rw [mul_assoc, units_cancel hn, units_cancel hn] at a
    exact a
  · exact (log_le_log_iff hb ha).mp ((div_le_div_iff_of_pos_right du).mp del)
  · apply (log_le_log_iff ha (by positivity)).mp
    rw [log_mul hg.ne' (by positivity), log_rpow (by norm_num)]
    have a := mul_le_mul_of_nonneg_right high du.le
    rw [sub_mul, units_cancel hn, units_cancel hn] at a
    linarith only [a]
  · apply (log_le_log_iff hh (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_rpow hg, log_rpow (by norm_num)]
    have a := mul_le_mul_of_nonneg_right gcd du.le
    rw [sub_mul, mul_assoc, units_cancel hn, units_cancel hn] at a
    linarith only [a]

/-- The same global length is paid by every donor, including a deleted row. -/
theorem donor_length {n : ℕ} {g N : ℝ} (hn : 3 ≤ n)
    (place : (n * level n g + 24 * n - 54) * log 2 ≤ log N) :
    alpha * log g + 1 ≤ 4 * log N := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 / 2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have paid := mul_le_mul_of_nonneg_right h logTwo.le
  have cancel := congrArg (fun x : ℝ => alpha * x) (units_cancel (by omega : 0 < n) g)
  unfold level at place
  linarith only [place, cancel, paid, hl]

/-- A uniform polynomial saving after converting the degree to the genus scale. -/
theorem gcd_power {n : ℕ} {g G : ℝ} (hn : 0 < n) (hg : 0 < g) (hh : 0 < G)
    (u : level n g ≤ 56600000) (gcd : bits n G ≤ gcdGoal (level n g)) :
    G ≤ g ^ (2 - alpha - 1 / 10000) := by
  apply (log_le_log_iff hh (by positivity)).mp
  rw [log_rpow hg]
  rw [gcd_scale] at gcd
  have ub := scale_level n g
  unfold kappa at ub
  have b : bits n G ≤ (2 - alpha - 1 / 10000) * bits n g := by
    linarith only [ub, u, gcd]
  have a := mul_le_mul_of_nonneg_right b (units hn).le
  rw [mul_assoc, units_cancel hn, units_cancel hn] at a
  exact a

theorem anchor_room {n k A g : ℕ} (hn : 0 < n) (hk : k ≤ 2097152) (ha : 0 < A)
    (hg : 0 < g) (high : bits n A ≤ (3 - kappa) * level n g - 5000) :
    4 * ((k + 2) * A + k + 2) ≤ g := by
  rw [scale_level] at high
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := mul_le_mul_of_nonneg_right high (units hn).le
  rw [sub_mul, units_cancel hn, units_cancel hn] at hc
  have hl := mul_le_mul_of_nonneg_right h logTwo.le
  have pow : (2 : ℝ) ^ 25 * A ≤ g := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith only [hc, hl, logTwo]
  have hpow : 2 ^ 25 * A ≤ g := by exact_mod_cast pow
  have hmul := Nat.mul_le_mul_right A hk
  nlinarith only [hmul, hpow, hk, ha]

theorem ancillary_pos {g B : ℝ} (hg : 1 ≤ g) (hb : g ^ ((99 : ℝ) / 100) ≤ B) :
    1 ≤ B :=
  (one_le_rpow hg (by norm_num)).trans hb

end EveryGenus37.Bounds
