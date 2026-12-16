import Density.Margin

namespace Density
open Real

/-- Extra room available at the requested coefficient, in bits per degree. -/
def coverBits : ℕ := 550000

def coarseG : ℕ := 3*A + coverBits + 4 - U/4

theorem coarseG_eq : coarseG = 2035948124011 := by
  rw [coarseG, A_eq, U_eq, coverBits]

theorem coarse_margin : ((4:ℝ)/3+1/400000) * coarseG < L := by
  rw [coarseG_eq, L_eq]
  norm_num

theorem coarse_gain {n g : ℕ} (hn : 0 < n)
    (h : Real.log g ≤ (coarseG:ℝ) * scale n) :
    ((4:ℝ)/3+1/400000) * Real.log g < (L:ℝ) * scale n := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num)) ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right coarse_margin (scale_pos hn)

theorem coarse_log_bound {n g I N h : ℕ} (hn : 0 < n) (hg : 2 ≤ g)
    (hI : 0 < I) (hcount : 4*h = n*U) (hi : I * 2^h ≤ N^3)
    (hu : log N ≤ ((A:ℝ)+1)*scale n)
    (harea : (g:ℝ)-1 ≤ I * (2:ℝ)^(coverBits*n)) :
    Real.log g ≤ (coarseG:ℝ) * scale n := by
  have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hl := Real.log_le_log (by linarith : (0:ℝ) < g)
    (show (g:ℝ) ≤ 2*(I * (2:ℝ)^(coverBits*n)) by linarith)
  have hi' := Real.log_le_log (by positivity : (0:ℝ) < (I:ℝ)*2^h)
    (by exact_mod_cast hi : (I:ℝ)*2^h ≤ (N:ℝ)^3)
  rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, Nat.cast_mul, mul_assoc] at hl
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat] at hi'
  have hh : 4*((h:ℝ)*log 2) = U * scale n := by
    rw [← mul_assoc, scale, ← mul_assoc, mul_comm (U:ℝ)]
    exact congrArg (fun z : ℝ => z*log 2) (by exact_mod_cast hcount)
  have hs : Real.log 2 ≤ scale n := le_mul_of_one_le_left (Real.log_pos (by norm_num)).le
    (by exact_mod_cast hn)
  rw [A_eq] at hu
  rw [U_eq] at hh
  rw [coarseG_eq]
  change log (g:ℝ) ≤ log 2 + (log I + coverBits * scale n) at hl
  norm_num [coverBits] at hu hh hl ⊢
  linarith

end Density
