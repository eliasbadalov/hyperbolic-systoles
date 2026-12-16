import EveryGenus37.BoundsSampling
import Mathlib.Data.Fintype.BigOperators

/-! Unit-cube packing for every finite subset of scaled dual frequencies.
Using a sign and a floor of the absolute value avoids negative indices. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset

def bin : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)

theorem bin_nonneg (k : ℕ) : 0 ≤ bin k := by
  match k with
  | 0 | 1 => norm_num [bin]
  | j+2 =>
    rw [bin]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem bin_bound (M : ℕ) : (∑ j ∈ range M, bin j) ≤ 3 := by
  have exact_sum (k : ℕ) :
      (∑ j ∈ range (k+2), bin j) = 3 - 1 / ((k : ℝ) + 1) := by
    induction k with
    | zero => norm_num [sum_range_succ, bin]
    | succ k ih =>
      rw [show k.succ + 2 = (k+2)+1 by omega, sum_range_succ, ih, bin, Nat.cast_succ]
      ring
  match M with
  | 0 | 1 => norm_num [bin]
  | j+2 => rw [exact_sum]; exact sub_le_self _ (by positivity)

def decay (x : ℝ) := 1 / (max 1 |x|) ^ 2

theorem decay_bin (x : ℝ) : decay x ≤ bin ⌊|x|⌋₊ := by
  have h : (⌊|x|⌋₊ : ℝ) ≤ max 1 |x| := (Nat.floor_le (abs_nonneg _)).trans (le_max_right _ _)
  have a : 1 ≤ max 1 |x| := le_max_left _ _
  unfold decay
  generalize ⌊|x|⌋₊ = k at h ⊢
  match k with
  | 0 | 1 =>
    rw [bin]
    simpa using (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := 2) a))
  | j+2 =>
    push_cast at h
    rw [bin]
    calc
      _ ≤ 1 / ((j : ℝ) + 2) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h _)
      _ ≤ _ := by
        field_simp
        linarith

theorem same_cell {x y : ℝ} (hs : decide (0 ≤ x) = decide (0 ≤ y))
    (hb : ⌊|x|⌋₊ = ⌊|y|⌋₊) : |x - y| ≤ 1 := by
  have a := Nat.floor_le (abs_nonneg x)
  have b := Nat.floor_le (abs_nonneg y)
  have c := Nat.lt_floor_add_one |x|
  have d := Nat.lt_floor_add_one |y|
  rw [hb] at a c
  have eq : 0 ≤ x ↔ 0 ≤ y := by simpa using hs
  rw [abs_le]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at a c
    rw [abs_of_nonneg (eq.mp hx)] at a b c d
    constructor <;> linarith
  · rw [abs_of_neg (lt_of_not_ge hx)] at a c
    rw [abs_of_neg (lt_of_not_ge (mt eq.mpr hx))] at a b c d
    constructor <;> linarith

theorem packing {S I : Type*} [Fintype S] [Fintype I] (x : S → I → ℝ)
    (sep : ∀ s t, s ≠ t → 1 < ∏ i, |x s i - x t i|) :
    (∑ s, ∏ i, decay (x s i)) ≤ 6 ^ Fintype.card I := by
  classical
  let M := (∑ s, ∑ i, ⌊|x s i|⌋₊) + 1
  have hM (s : S) (i : I) : ⌊|x s i|⌋₊ < M := by
    apply Nat.lt_succ_of_le
    apply le_trans _ (single_le_sum (f := fun s => ∑ i, ⌊|x s i|⌋₊)
      (fun _ _ => Nat.zero_le _) (mem_univ s))
    exact single_le_sum (f := fun j => ⌊|x s j|⌋₊) (fun _ _ => Nat.zero_le _) (mem_univ i)
  let T := Bool × Fin M
  let idc (s : S) (i : I) : T := (decide (0 ≤ x s i), ⟨_,hM s i⟩)
  have inj : Function.Injective idc := by
    intro s t e
    by_contra ne
    apply (not_le.mpr (sep s t ne))
    apply prod_le_one₀ (fun i _ => abs_nonneg _)
    intro i _
    have he := congrFun e i
    exact same_cell (congrArg Prod.fst he) (congrArg (fun z : T => z.2.val) he)
  let w (z : T) := bin z.2.val
  have one : ∑ z : T, w z ≤ 6 := by
    unfold w T
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_eq_sum_range]
    linarith [bin_bound M]
  let F (z : I → T) := ∏ i, w (z i)
  have hn (z : T) : 0 ≤ w z := bin_nonneg _
  calc
    _ ≤ ∑ s, F (idc s) := by
      exact sum_le_sum fun s _ => prod_le_prod₀
        (fun i _ => by unfold decay; positivity) (fun i _ => decay_bin _)
    _ = ∑ z ∈ univ.image idc, F z := (sum_image inj.injOn).symm
    _ ≤ ∑ z, F z := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => prod_nonneg (fun i _ => hn _))
    _ = ∏ _i : I, ∑ z : T, w z := (Fintype.prod_sum (fun _i : I => w)).symm
    _ ≤ ∏ _i : I, (6 : ℝ) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hn _) (fun _ _ => one)
    _ = _ := by simp

end EveryGenus37.Bounds
