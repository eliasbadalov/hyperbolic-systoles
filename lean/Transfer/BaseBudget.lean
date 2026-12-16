import Density.CoarseMargin

open Density Real
namespace Transfer

/-- Upper bound for the common genus minus one. Keep the inherited
sign saving and include all costs of the two reserved primes. -/
theorem common_cost {n g I N l : ℕ} (hn : 0 < n) (hg : 2 ≤ g)
    (hI : 0 < I) (hcount : 4*l = n*U) (hi : I * 2^l ≤ N^3)
    (hu : log N ≤ ((A:ℝ)+5)*scale n)
    (harea : (g:ℝ)-1 ≤ ((15:ℝ)^n)^4 * I * (2:ℝ)^(coverBits*n)) :
    log g ≤ 2035948124039 * scale n := by
  have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hl := log_le_log (by linarith : (0:ℝ) < g)
    (show (g:ℝ) ≤ 2*(((15:ℝ)^n)^4 * I * (2:ℝ)^(coverBits*n)) by linarith)
  have hi' := log_le_log (by positivity : (0:ℝ) < (I:ℝ)*2^l)
    (by exact_mod_cast hi : (I:ℝ)*2^l ≤ (N:ℝ)^3)
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_mul] at hl
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat] at hi'
  have hh : 4*((l:ℝ)*log 2) = U * scale n := by
    rw [← mul_assoc, scale, ← mul_assoc, mul_comm (U:ℝ)]
    exact congrArg (fun z : ℝ => z*log 2) (by exact_mod_cast hcount)
  have hs : Real.log 2 ≤ scale n := le_mul_of_one_le_left (Real.log_pos (by norm_num)).le
    (by exact_mod_cast hn)
  have h15 : (n:ℝ)*log 15 ≤ 4 * scale n := by
    rw [scale,← mul_assoc,mul_comm (4:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [log_pow,Nat.cast_ofNat] using
      log_le_log (show (0:ℝ) < 15 by norm_num) (show (15:ℝ) ≤ 2^4 by norm_num)
  rw [A_eq] at hu
  rw [U_eq] at hh
  norm_num [coverBits,scale] at hl hu hh hs h15 ⊢
  linarith

end Transfer
