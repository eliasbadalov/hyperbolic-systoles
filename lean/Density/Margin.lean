import Density.Schedule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Density

def A : ℕ := 3*d+C+6
def B : ℕ := F+3
def G : ℕ := 3*A+3*C/2+6-U/4
def L : ℕ := 4*A-4*B

theorem A_eq : A = 678659036710 := by rw [A, d_eq]; decide
theorem B_eq : B = 8388611 := by decide
theorem G_eq : G = 2035947949013 := by rw [G, A_eq, U_eq]; decide
theorem L_eq : L = 2714602592396 := by rw [L, A_eq, B_eq]

theorem cross_margin : 400000 * (3*L - 4*G) - 3*G = 284610552961 := by
  rw [G_eq, L_eq]

theorem margin : ((4:ℝ)/3+1/400000) * G < L := by
  rw [G_eq, L_eq]
  norm_num

theorem tower_threshold : 4 + 2 * Real.sqrt (3 + (U:ℝ)) < 22000 := by
  rw [U_eq]
  norm_num
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 118144495 by norm_num)
  nlinarith [sq_nonneg (Real.sqrt 118144495 - 10998)]

noncomputable def scale (n : ℕ) := (n:ℝ) * Real.log 2

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n :=
  mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))

theorem strict_gain {n g : ℕ} (hn : 0 < n)
    (h : Real.log g ≤ (G:ℝ) * scale n) :
    ((4:ℝ)/3+1/400000) * Real.log g < (L:ℝ) * scale n := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num)) ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right margin (scale_pos hn)

/-- Volume calculation in natural log units. The last three terms in the
formula for g−1 include the finite Euler factors through J and the
projective normalization through cancellation of the two factors of 2.
The lower bound on J avoids a separate disk-area theorem. -/
theorem volume_bounds {n g : ℕ} (hn : 0 < n) (hg : 2 ≤ g)
    {δ ζ ρ denom J level : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ (C:ℝ) * scale n)
    (hζ : 0 ≤ ζ) (hζ' : ζ ≤ scale n)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ scale n)
    (hd : 0 ≤ denom) (hd' : denom ≤ 6 * scale n)
    (hl : (A:ℝ)*scale n ≤ level) (hl' : level ≤ ((A:ℝ)+1)*scale n)
    (hj : 2*level ≤ J) (hj' : J ≤ 3*level)
    (formula : Real.log ((g:ℝ)-1) =
      3/2*δ + ζ + ρ - denom + J - (U:ℝ)/4 * scale n) :
    n < g ∧ Real.log g ≤ (G:ℝ) * scale n := by
  have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
  have he : 0 < (g:ℝ)-1 := by linarith
  have hs := scale_pos hn
  have hlog : Real.log 2 ≤ scale n := by
    unfold scale
    exact le_mul_of_one_le_left (Real.log_pos (by norm_num)).le (by exact_mod_cast hn)
  rw [U_eq] at formula
  rw [A_eq] at hl hl'
  rw [G_eq]
  norm_num [C] at hδ' formula hl hl' ⊢
  constructor
  · have hlow : 2*scale n ≤ Real.log ((g:ℝ)-1) := by linarith
    have h2 : (1:ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h
      linarith
    have hsn : (n:ℝ) ≤ 2*scale n := by
      unfold scale
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
    have : (n:ℝ) < g := by linarith [Real.log_le_sub_one_of_pos he]
    exact_mod_cast this
  · have hx := Real.log_le_log (show (0:ℝ) < g by linarith)
      (show (g:ℝ) ≤ 2*((g:ℝ)-1) by linarith)
    rw [Real.log_mul (by norm_num) he.ne'] at hx
    linarith

end Density
