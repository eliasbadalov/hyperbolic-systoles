import Density.Factorial

open Real Chebyshev Finset
noncomputable section
namespace Density.Primes

/-- Twice applying the 30-term Chebyshev comparison leaves a remainder
at scale N/72, where the elementary bound with constant log 4 suffices. -/
theorem theta_gap_aux {m N K : ℕ} (hm : 1000 ≤ m) (hl : 360*m ≤ N)
    (hu : N < 360*(m+1)) (hk : N = 2*K)
    (err : 7*(log N + 1) + 4*√(N:ℝ)*log N ≤ (N:ℝ)/200*log 2) :
    (N:ℝ)/2 * log 2 < θ (N:ℝ) - θ (K:ℝ) := by
  have lower := (score_approx (by omega : 0 < 12*m) (by omega : 30*(12*m) ≤ N)).1
  have up₁ := (score_approx (by omega : 0 < 6*(m+1)) (by omega : 30*(6*(m+1)) ≤ N)).2
  have up₂ := (score_approx (by omega : 0 < m+1) (by omega : 30*(m+1) ≤ N)).2
  have h₁ := (score_sandwich (12*m)).2.trans
    (psi_mono (by exact_mod_cast (show 30*(12*m) ≤ N by omega) :
      (↑(30*(12*m):ℕ):ℝ) ≤ N))
  have h₂ := (score_sandwich (6*(m+1))).1
  rw [show 5*(6*(m+1)) = 30*(m+1) by omega] at h₂
  have h₃ := (score_sandwich (m+1)).1
  have h₄ := (theta_le_psi (K:ℝ)).trans (psi_mono
    (by exact_mod_cast (show K ≤ 30*(6*(m+1)) by omega) :
      (K:ℝ) ≤ (↑(30*(6*(m+1)):ℕ):ℝ)))
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₅ := psi_sub_theta_le hN
  have hU : (1:ℝ) ≤ ↑(5*(m+1):ℕ) := by exact_mod_cast (show 1 ≤ 5*(m+1) by omega)
  have hUN : (↑(5*(m+1):ℕ):ℝ) ≤ N := by exact_mod_cast (show 5*(m+1) ≤ N by omega)
  have h₆ := psi_le hU
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat] at h₆
  have h₇ := mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hUN)
    (by norm_num : (0:ℝ) ≤ 2)) (log_le_log (by linarith : (0:ℝ) < ↑(5*(m+1):ℕ)) hUN)
      (log_nonneg hU) (by positivity)
  have main : (5*(m:ℝ)-7)*slope ≤
      θ (N:ℝ) - θ (K:ℝ) + 2*log 2*(5*((m:ℝ)+1)) +
        (7*(log N + 1) + 4*√(N:ℝ)*log N) := by
    push_cast at lower up₁ up₂ h₁ h₂ h₃ h₄ h₆ h₇
    linarith only [lower, up₁, up₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hu' : (N:ℝ) < 360*((m:ℝ)+1) := by exact_mod_cast hu
  have slo := mul_le_mul_of_nonneg_left slope_low (by linarith : (0:ℝ) ≤ 5*m-7)
  have hnum : (N:ℝ)/2 + N/200 + 2*(5*((m:ℝ)+1)) < (5*(m:ℝ)-7)*39 := by linarith
  have hfin := mul_lt_mul_of_pos_right hnum (log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [main, slo, hfin, err]

theorem theta_gap (b : ℕ) (hb : 31 ≤ b) :
    (2:ℝ)^(b-1)*log 2 < θ (2^b) - θ (2^(b-1)) := by
  let N : ℕ := 2^b
  have hN : 2^31 ≤ N := Nat.pow_le_pow_right (by decide) hb
  have he : N = 2*(2^(b-1)) := by unfold N; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h := theta_gap_aux (m := N/360) (by omega) (by omega) (by omega)
    he (dyadic_error hb rfl)
  rw [show (N:ℝ)/2 = ↑(2^(b-1):ℕ) by rw [he]; push_cast; ring] at h
  unfold N at h
  push_cast at h
  exact h

def intervalPrimes (lo hi : ℕ) := hi.primesLE \ lo.primesLE

theorem interval_mem {lo b p : ℕ} (hb : 2 ≤ b)
    (hp : p ∈ intervalPrimes lo (2^b)) : p.Prime ∧ lo < p ∧ p < 2^b := by
  obtain ⟨h, h'⟩ := mem_sdiff.mp hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp h
  exact ⟨hpr, lt_of_not_ge (fun hl => h' (Nat.mem_primesLE.mpr ⟨hl, hpr⟩)),
    hle.lt_of_ne (fun e => Nat.Prime.not_prime_pow hb (e ▸ hpr))⟩

theorem band_count (b : ℕ) (hb : 31 ≤ b) :
    (2:ℝ)^(b-1) < (b:ℝ) * (intervalPrimes (2^(b-1)) (2^b)).card := by
  let n : ℕ := 2^b
  let k : ℕ := 2^(b-1)
  have hk : k ≤ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have he : θ (2^b) - θ (2^(b-1)) =
      ∑ p ∈ intervalPrimes k n, log p := by
    rw [show (2:ℝ)^b = n by unfold n; push_cast; rfl,
      show (2:ℝ)^(b-1) = k by unfold k; push_cast; rfl,
      theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log]
    exact (sum_sdiff_eq_sub (Nat.primesLE_mono hk)).symm
  have h := theta_gap b hb
  rw [he] at h
  have hle (p : ℕ) (hp : p ∈ intervalPrimes k n) : log p ≤ (b:ℝ) * log 2 := by
    obtain ⟨hpr, -, hpn⟩ := interval_mem (by omega : 2 ≤ b) hp
    rw [← log_pow]
    exact log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpn.le)
  have hlt := h.trans_le (sum_le_sum hle)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (↑(intervalPrimes k n).card : ℝ)] at hlt
  exact (mul_lt_mul_iff_left₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp hlt

end Density.Primes
