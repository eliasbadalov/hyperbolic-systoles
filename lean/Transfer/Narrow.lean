import Density.Arch

open Density Real
noncomputable section
namespace Transfer

def floorBits : ℕ := 14000
def orbitCutoff (n : ℕ) : ℝ := exp (2714636090840 * scale n / 2)
def orbitBound : ℝ := 4 / ((2:ℝ)^floorBits)^2

theorem orbit_small : ((2:ℝ)^r) * orbitBound < 1 := by
  unfold orbitBound
  rw [← mul_div_assoc,div_lt_one (by positivity),show (4:ℝ) = 2^2 by norm_num,
    ← pow_add,← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by decide : r+2 < floorBits*2)

theorem orbit_coordinate (x z N : ℂ) (t : ℝ) (ht : 1 ≤ t)
    (he : z*N^2 = x-2) (hx : ‖x‖ ≤ 2*t) (hN : t * ((2:ℝ)^floorBits)^2 ≤ ‖N‖^2) :
    ‖z‖ ≤ orbitBound := by
  have h := congrArg norm he
  rw [norm_mul, norm_pow] at h
  have hu : ‖x-2‖ ≤ 2*t+2 := (norm_sub_le x _).trans
    (add_le_add hx (by norm_num : ‖(2:ℂ)‖ ≤ 2))
  have h' := mul_le_mul_of_nonneg_left hN (norm_nonneg z)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < ((2:ℝ)^floorBits)^2)).mpr
  apply (mul_le_mul_iff_left₀ (by linarith : (0:ℝ) < t)).mp
  linarith

end Transfer
