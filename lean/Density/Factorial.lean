import Density.ChebyshevWeight

open Real
noncomputable section
namespace Density.Primes

def slope := 30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6

theorem slope_low : 39 * log 2 ≤ slope := by
  have h := log_le_log (by positivity : (0:ℝ) < 2^39 * 15^15 * 10^10 * 6^6)
    (by norm_num : (2:ℝ)^39 * 15^15 * 10^10 * 6^6 ≤ 30^30)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold slope
  linarith

def mainTerm (n : ℕ) := (n:ℝ) * log n - n

theorem lf_bounds {n N : ℕ} (hn : 0 < n) (hu : n ≤ N) :
    mainTerm n ≤ lf n ∧ lf n ≤ mainTerm n + log N + 1 := by
  have h := Real.sum_log_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [Nat.floor_natCast, sum_log_eq_log_factorial] at h
  have he := Real.le_sum_log_nat n
  rw [sum_log_eq_log_factorial] at he
  exact ⟨he, h.trans (by unfold mainTerm; linarith [log_le_log (show (0:ℝ) < n by positivity) (show (n:ℝ) ≤ N by exact_mod_cast hu)])⟩

theorem main_cancel {m : ℕ} (hm : 0 < m) :
    mainTerm (30*m) + mainTerm m - mainTerm (15*m) - mainTerm (10*m) - mainTerm (6*m)
      = m * slope := by
  unfold mainTerm slope
  push_cast
  rw [log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by positivity)]
  ring

theorem score_approx {m N : ℕ} (hm : 0 < m) (hu : 30*m ≤ N) :
    (m:ℝ)*slope - 3*(log N + 1) ≤ score m ∧
    score m ≤ (m:ℝ)*slope + 2*(log N + 1) := by
  obtain ⟨h1, h2⟩ := lf_bounds (by omega) hu
  obtain ⟨h3, h4⟩ := lf_bounds hm (by omega : m ≤ N)
  obtain ⟨h5, h6⟩ := lf_bounds (by omega) (by omega : 15*m ≤ N)
  obtain ⟨h7, h8⟩ := lf_bounds (by omega) (by omega : 10*m ≤ N)
  obtain ⟨h9, h10⟩ := lf_bounds (by omega) (by omega : 6*m ≤ N)
  rw [← main_cancel hm, score]
  constructor <;> linarith

theorem log_two_half : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

/-- A uniform error estimate for every dyadic endpoint from 2³¹ on. -/
theorem dyadic_size {b : ℕ} (hb : 31 ≤ b) : (1000*(b:ℝ))^2 ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (31:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ (2:ℝ) k, Nat.cast_succ]
    nlinarith [sq_nonneg ((k:ℝ)-31)]

theorem dyadic_error {b N : ℕ} (hb : 31 ≤ b) (he : N = 2^b) :
    7 * (log N + 1) + 4 * √(N:ℝ) * log N ≤ (N:ℝ) / 200 * log 2 := by
  have he' : (N:ℝ) = 2^b := by exact_mod_cast he
  have hlog : log N = (b:ℝ)*log 2 := by rw [he', log_pow]
  have hb' : (31:ℝ) ≤ b := by exact_mod_cast hb
  have hN := (dyadic_size hb).trans_eq he'.symm
  have hs : 1000 * (b:ℝ) ≤ √(N:ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hN
  have h₁ : 7*((b:ℝ)+2) ≤ (N:ℝ)/1000 := by nlinarith [sq_nonneg ((b:ℝ)-31)]
  have h₂ : 4*√(N:ℝ)*b ≤ (N:ℝ)/250 := by
    nlinarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (N:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  rw [hlog]
  linarith [log_two_half, mul_le_mul_of_nonneg_right h₁ (log_pos (by norm_num : (1:ℝ) < 2)).le,
    mul_le_mul_of_nonneg_right h₂ (log_pos (by norm_num : (1:ℝ) < 2)).le]

end Density.Primes
