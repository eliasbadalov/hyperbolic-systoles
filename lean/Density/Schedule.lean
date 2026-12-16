import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

open Finset
namespace Density

def r : ℕ := 27000
def F : ℕ := 2 ^ 23
def C : ℕ := 250000
def width (j : ℕ) : ℕ := max 31 (1 + (j+1)/2)
def request (j : ℕ) : ℕ := (2*F-j)/(2*width j)
def U : ℕ := ∑ j ∈ range r, request j
def d : ℕ := ∑ j ∈ range r, width j * request j

/-- A balanced tree of additions, with bounded reduction depth. -/
private def block (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k+1, a => block f k a + block f k (a + 2^k)

private theorem block_spec (f : ℕ → ℕ) (k a : ℕ) :
    block f k a = ∑ j ∈ range (2^k), f (a+j) := by
  induction k generalizing a with
  | zero => simp [block]
  | succ k ih =>
    rw [block, ih, ih, pow_succ, Nat.mul_two, sum_range_add]
    simp only [Nat.add_assoc]

private def padded (f : ℕ → ℕ) (j : ℕ) := if j < r then f j else 0

private theorem schedule_spec (f : ℕ → ℕ) :
    ∑ j ∈ range r, f j = block (padded f) 15 0 := by
  rw [block_spec]
  simp only [Nat.zero_add]
  rw [show (2:ℕ)^15 = r + 5768 from by decide, sum_range_add]
  have ht : ∑ j ∈ range 5768, padded f (r+j) = 0 := by
    apply sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)
  rw [ht, Nat.add_zero]
  exact sum_congr rfl fun j hj => (ite_eq_left (mem_range.mp hj)).symm

set_option maxHeartbeats 12000000 in
theorem U_eq : U = 118144492 := by
  rw [U, schedule_spec]
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem d_eq : d = 226219595568 := by
  rw [d, schedule_spec]
  decide +kernel

theorem width_bounds {j : ℕ} (hj : j < r) :
    31 ≤ width j ∧ width j ≤ 13501 ∧ j ≤ 2*(width j - 1) := by
  unfold r at hj
  unfold width
  omega

theorem request_bounds {j : ℕ} (hj : j < r) :
    0 < request j ∧ 2 * width j * request j + j ≤ 2*F := by
  obtain ⟨hl, hu, -⟩ := width_bounds hj
  have hF : F = 8388608 := by decide
  unfold r at hj
  unfold request
  constructor
  · exact Nat.div_pos (by omega) (by omega)
  · have h := Nat.mul_div_le (2*F-j) (2*width j)
    omega

theorem square_capacity {j p : ℕ} (hj : j < r) (hp : 2^(width j-1) < p) :
    2 ^ j < p ^ 2 := by
  calc
    _ ≤ 2 ^ (2 * (width j - 1)) :=
      Nat.pow_le_pow_right (by decide) (width_bounds hj).2.2
    _ = (2 ^ (width j-1)) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    _ < _ := Nat.pow_lt_pow_left hp (by decide)

end Density
