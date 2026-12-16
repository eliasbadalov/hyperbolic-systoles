import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! The one-denominator choice in A4. All logarithmic weights here are in bits. -/
noncomputable section
namespace EveryGenus37.Bounds

def kAff (t : ℝ) : ℝ := 1100000 + 997152 * (t - 28300000) / 28300000

def count (t : ℝ) : ℕ := 1100000 + ⌊997152 * (t - 28300000) / 28300000⌋₊

theorem count_bounds {t : ℝ} (l : 28300000 ≤ t) (u : t ≤ 56600000) :
    1100000 ≤ count t ∧ count t ≤ 2097152 ∧
      kAff t - 1 < count t ∧ (count t : ℝ) ≤ kAff t := by
  let x := 997152 * (t - 28300000) / 28300000
  have hx : 0 ≤ x := by unfold x; linarith
  have ht : x ≤ 997152 := by unfold x; linarith
  have h := Nat.floor_le hx
  have h' := Nat.lt_floor_add_one x
  have hc : (count t : ℝ) = 1100000 + (⌊x⌋₊ : ℝ) := by
    unfold count x
    push_cast
    rfl
  change 1100000 ≤ count t ∧ count t ≤ 2097152 ∧
    1100000 + x - 1 < count t ∧ (count t : ℝ) ≤ 1100000 + x
  refine ⟨Nat.le_add_right _ _, ?_, by linarith, by linarith⟩
  exact_mod_cast (show (count t : ℝ) ≤ 2097152 by linarith)

def prefixSum (w : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, w i

theorem prefix_step (w : ℕ → ℝ) (j : ℕ) :
    prefixSum w (j + 1) = prefixSum w j + w j := Finset.sum_range_succ _ _

private theorem prefix_inc {w : ℕ → ℝ} {a b : ℕ} {c : ℝ}
    (hab : a ≤ b) (h : ∀ i < b, w i ≤ c) :
    prefixSum w b ≤ prefixSum w a + ((b : ℝ) - a) * c := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have h' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [prefix_step, Nat.cast_succ]
    linarith [h b (Nat.lt_succ_self _)]

/-- The first 600000 and 1100000 entries are bounded at 25 and 26 bits
respectively. All entries are indexed from zero. -/
theorem prefix_bounds {w : ℕ → ℝ} {k : ℕ} (hk : 1100000 ≤ k)
    (h16 : ∀ i < k, 16 ≤ w i) (h25 : ∀ i < 600000, w i ≤ 25)
    (h26 : ∀ i < 1100000, w i ≤ 26) (h27 : ∀ i < k, w i ≤ 27) :
    16 * k ≤ prefixSum w k ∧ prefixSum w k ≤ 27 * k - 1700000 := by
  constructor
  · calc
      16 * (k : ℝ) = ∑ _i ∈ Finset.range k, (16 : ℝ) := by simp [mul_comm]
      _ ≤ prefixSum w k := Finset.sum_le_sum fun i hi => h16 i (Finset.mem_range.mp hi)
  · have a := prefix_inc (Nat.zero_le _) h25
    have b := prefix_inc (show 600000 ≤ 1100000 by decide) h26
    have c := prefix_inc hk h27
    have z : prefixSum w 0 = 0 := by simp [prefixSum]
    push_cast at a b c
    linarith

theorem target_between {t R ν : ℝ}
    (l : 28300000 ≤ t) (u : t ≤ 56600000) (r : 0 ≤ R) (s : R ≤ 22366)
    (low : 16 * count t ≤ ν) (high : ν ≤ 27 * count t - 1700000) :
    ν ≤ t + 180 - R ∧ t + 180 - R < 2 * ν := by
  obtain ⟨_, _, a, b⟩ := count_bounds l u
  unfold kAff at a b
  constructor <;> linarith

/-- Start all depths at 1, then double exactly the first j weights.
Return the last feasible prefix, with the two-sided residual guarantee. -/
theorem choose_depth {w : ℕ → ℝ} {t R : ℝ}
    (l : 28300000 ≤ t) (u : t ≤ 56600000) (r : 0 ≤ R) (s : R ≤ 22366)
    (h16 : ∀ i < count t, 16 ≤ w i) (h25 : ∀ i < 600000, w i ≤ 25)
    (h26 : ∀ i < 1100000, w i ≤ 26) (h27 : ∀ i < count t, w i ≤ 27) :
    ∃ j < count t,
      (∀ i, j < i → i ≤ count t → t + 180 - R < prefixSum w (count t) + prefixSum w i) ∧
      R + 20 ≤ t + 200 - (prefixSum w (count t) + prefixSum w j) ∧
      t + 200 - (prefixSum w (count t) + prefixSum w j) < R + 47 := by
  obtain ⟨low, high⟩ := prefix_bounds (count_bounds l u).1 h16 h25 h26 h27
  obtain ⟨a, b⟩ := target_between l u r s low high
  let P := fun i => prefixSum w (count t) + prefixSum w i ≤ t + 180 - R
  let j := Nat.findGreatest P (count t)
  have hj : prefixSum w (count t) + prefixSum w j ≤ t + 180 - R := by
    apply Nat.findGreatest_spec (P := P) (Nat.zero_le _)
    simpa [P, prefixSum] using a
  have hj' : j < count t := by
    refine lt_of_le_of_ne (Nat.findGreatest_le _) ?_
    intro e
    change j = count t at e
    rw [e] at hj
    linarith
  have last : ∀ i, j < i → i ≤ count t → t + 180 - R < prefixSum w (count t) + prefixSum w i :=
    fun _ hi hi' => lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) hi hi')
  refine ⟨j, hj', last, by linarith, ?_⟩
  have next := last (j+1) (Nat.lt_succ_self _) hj'
  rw [prefix_step] at next
  linarith [h27 j hj']

end EveryGenus37.Bounds
