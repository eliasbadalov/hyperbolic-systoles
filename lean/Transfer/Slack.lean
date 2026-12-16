import Transfer.Window
import Transfer.Narrow

open Density Real
namespace Transfer.Window

variable {g n m : ℕ}

/-- Logarithmic charge of the variable part of a native index. -/
theorem available (w : Window g n m) :
    log (g:ℝ) < 2035948224045 * scale n + 3 * (m:ℝ) * n * log 3 := by
  have h : log 3 ≤ 2 * log 2 := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by norm_num : (0:ℝ) < 3)
      (by norm_num : (3:ℝ) ≤ 2^2)
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have hn := w.next
  unfold scale at *
  linarith

theorem native_margin (w : Window g n m) :
    (4/3 + 1/390000) * log g <
      2714636090840 * scale n + 4 * (m:ℝ) * n * log 3 := by
  linarith only [w.available,w.high,scale_pos w.positive]

theorem native_cutoff (w : Window g n m) :
    exp (((4/3 + 1/390000) * log g)/2) < orbitCutoff n * (((3:ℝ)^m)^n)^2 := by
  rw [orbitCutoff,← exp_log (show 0 < ((3:ℝ)^m)^n by positivity),
    ← exp_nat_mul,← exp_add,exp_lt_exp,log_pow,log_pow]
  push_cast
  linarith only [w.native_margin]

theorem main_size (w : Window g n m) {B : ℕ} (hb : 0 < B)
    (hl : 2035948124039 * scale n ≤ log B) :
    exp (14/15 * log g) ≤ (B:ℝ) * (((3:ℝ)^(3*n))^m) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [w.low,w.available,hl,scale_pos w.positive]

theorem charge (w : Window g n m) {i : ℕ} (hi : i ≤ 460000000000) :
    log g < (2035948224045 + 2208000000000) * scale n + 3 * ((m-i:ℕ):ℝ)*n*log 3 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 3^5) (by norm_num : (3:ℝ)^5 ≤ 2^8)
  rw [log_pow,log_pow] at h
  push_cast at h
  have h₁ : (i:ℝ) ≤ 460000000000 := by exact_mod_cast hi
  have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ (i:ℝ)*n by positivity)
  have hu := mul_le_mul_of_nonneg_right h₁ (scale_pos w.positive).le
  have ha := w.available
  rw [Nat.cast_sub (show i ≤ m by have := w.level_size.1; omega)]
  unfold scale at *
  linarith only [h₂,hu,ha]

theorem lower_cutoff (w : Window g n m) (i : ℕ) (hi : i ≤ 460000000000)
    (y C : ℕ) (hy : 3^(m-i) ≤ y) (hC : 0 < C)
    (hc : 450000000000 * scale n ≤ log C) :
    4^n * exp ((4/5 * log g)/2) < ((y:ℝ)^n * C)^2 := by
  have hy' := log_le_log (by positivity : (0:ℝ) < 3^(m-i))
    (show (3:ℝ)^(m-i) ≤ y by exact_mod_cast hy)
  rw [log_pow] at hy'
  have hpos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have huse := mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℝ) n)
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_exp,show (4:ℝ) = 2^2 by norm_num,
    log_pow,log_pow,log_pow,log_mul (by positivity) (by positivity),log_pow]
  push_cast
  have hl := w.low
  have ha := w.charge hi
  have hn := scale_pos w.positive
  unfold scale at *
  linarith only [huse,hl,ha,hn,hc]

end Transfer.Window
