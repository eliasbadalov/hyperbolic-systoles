import EveryGenus37.TraceIndexLocal
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact local and whole-row ratios in B.9. -/

namespace EveryGenus37.Trace

open Finset
set_option exponentiation.threshold 400

theorem slot_euler {Q : ℕ} (hQ : 0 < Q) (m : ℕ) :
    (slot Q (m + 1) : ℝ) =
      (Q : ℝ) ^ (3 * (m + 1)) * (1 - ((Q : ℝ) ^ 2)⁻¹) := by
  have h : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [slot, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 2 Q hQ), Nat.cast_pow,
    Nat.cast_pow, Nat.cast_one, show 3 * (m + 1) = 3 * m + 1 + 2 by omega,
    pow_add _ (3 * m + 1)]
  field_simp

def deletion (p e v : ℕ) : ℕ :=
  if v = 0 then p ^ (6 * e - 4) * (p ^ 4 - 1) else p ^ (6 * e)

/-- With positive M-depth v the Euler factor survives. At v=0 it disappears. -/
theorem slot_delete {e : ℕ} (he : 1 ≤ e) (p v : ℕ) :
    slot (p ^ 2) (v + e) = slot (p ^ 2) v * deletion p e v := by
  cases v with
  | zero =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [zero_add, slot, slot, one_mul, deletion, ite_eq_left rfl, ← pow_mul, ← pow_mul]
    rw [show 2 * (3 * a + 1) = 6 * (a + 1) - 4 by omega]
  | succ v =>
    rw [Nat.succ_add, slot, slot, deletion, ite_eq_right (Nat.succ_ne_zero _), ← pow_mul,
      ← pow_mul p 2 (3 * v + 1), show 2 * (3 * (v + e) + 1) = 2 * (3 * v + 1) + 6 * e by omega,
      pow_add]
    ring

theorem deletion_primary (p e v : ℕ) : p ^ (6 * e - 4) ∣ deletion p e v := by
  unfold deletion
  split
  · exact dvd_mul_right _ _
  · exact pow_dvd_pow _ (Nat.sub_le _ _)

theorem deletion_upper {p e : ℕ} (hp : p ≤ 2 ^ 27) (he : 1 ≤ e) (he' : e ≤ 2)
    (v : ℕ) : deletion p e v ≤ 2 ^ 324 := by
  calc
    deletion p e v ≤ p ^ (6 * e) := by
      unfold deletion
      split
      · refine (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_
        rw [← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ 6 * e)]
      · exact le_rfl
    _ ≤ (2 ^ 27) ^ (6 * e) := Nat.pow_le_pow_left hp _
    _ ≤ 2 ^ 324 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

variable {ι : Type*} [Fintype ι]

def rowFactor (p e : ℕ) (v : ι → ℕ) := ∏ i, deletion p e (v i)

theorem row_delete {e : ℕ} (he : 1 ≤ e) (p : ℕ) (v : ι → ℕ) :
    (∏ i, slot (p ^ 2) (v i + e)) = (∏ i, slot (p ^ 2) (v i)) * rowFactor p e v := by
  simp_rw [slot_delete he, prod_mul_distrib, rowFactor]

/-- Exactly n/2 slots over an inert rational mark, including all the
split fibres in the relative extension. -/
theorem row_primary {n : ℕ} (hn : n = 2 * Fintype.card ι) (p e : ℕ) (v : ι → ℕ) :
    p ^ (n * (3 * e - 2)) ∣ rowFactor p e v := by
  have h := prod_dvd_prod_of_dvd (s := univ) (fun _ => p ^ (6 * e - 4))
    (fun i => deletion p e (v i)) (fun _ _ => deletion_primary _ _ _)
  rw [prod_const, card_univ, ← pow_mul, show 6 * e - 4 = 2 * (3 * e - 2) by omega,
    show 2 * (3 * e - 2) * Fintype.card ι = n * (3 * e - 2) by rw [hn]; ring] at h
  exact h

theorem row_upper {n p e : ℕ} (hn : n = 2 * Fintype.card ι)
    (hp : p ≤ 2 ^ 27) (he : 1 ≤ e) (he' : e ≤ 2) (v : ι → ℕ) :
    rowFactor p e v ≤ 2 ^ (162 * n) := by
  have h := prod_le_prod₀ (s := univ) (f := fun i => deletion p e (v i))
    (g := fun _ => 2 ^ 324) (fun _ _ => Nat.zero_le _) (fun _ _ => deletion_upper hp he he' _)
  rw [prod_const, card_univ, ← pow_mul,
    show 324 * Fintype.card ι = 162 * n by rw [hn]; ring] at h
  exact h

end EveryGenus37.Trace
