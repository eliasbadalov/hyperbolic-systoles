import Density.PrimeGaps

open Finset Real
noncomputable section
namespace Density.Primes.Lists

variable {a : ℕ} (s : Lists a)

def saving (j : ℕ) : ℝ := (width j * request j : ℕ) * log 2 - log (s.step j)

theorem saving_nonneg {j : ℕ} (hj : j < r) : 0 ≤ s.saving j := by
  have h := log_le_log (by exact_mod_cast s.step_pos hj : (0:ℝ) < s.step j)
    (by exact_mod_cast s.step_bound hj : (s.step j:ℝ) ≤ 2^(width j * request j))
  rw [log_pow] at h
  exact sub_nonneg.mpr h

theorem early_saving {j : ℕ} (hj : j < 61) :
    (∑ p ∈ s.primes j, ((2^31-p : ℕ):ℝ)) ≤ 2^31 * s.saving j := by
  have hr := hj.trans (by decide : 61 < r)
  have h (p : ℕ) (hp : p ∈ s.primes j) :
      ((2^31-p : ℕ):ℝ) ≤ (2:ℝ)^31 * (31*log 2 - log p) := by
    obtain ⟨pp,_,hu,_⟩ := s.spec j hr p hp
    rw [early_width hj] at hu
    have hp' : (0:ℝ) < p := by exact_mod_cast pp.pos
    have hh := Real.log_le_sub_one_of_pos (div_pos hp' (by positivity : (0:ℝ) < 2^31))
    rw [log_div hp'.ne' (by positivity),log_pow] at hh
    rw [Nat.cast_sub hu.le,Nat.cast_pow,Nat.cast_ofNat]
    norm_num at hh ⊢
    linarith
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, sum_sub_distrib, sum_const, s.size _ hr, nsmul_eq_mul,
    saving, early_width hj, step, Nat.cast_prod,log_prod (fun p hp =>
      Nat.cast_ne_zero.mpr (s.spec j hr p hp).1.ne_zero), Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem level_saving : (2:ℝ)^100000 * s.level ≤ 2^d := by
  have h : (100000:ℝ) * 2^31 ≤ ∑ p ∈ s.early, ((2^31-p : ℕ):ℝ) := by
    exact_mod_cast s.total_gap
  rw [early, sum_biUnion (fun i hi j hj h =>
    s.disjoint i ((mem_range.mp hi).trans (by decide : 61 < r))
      j ((mem_range.mp hj).trans (by decide : 61 < r)) h)] at h
  have he := h.trans (sum_le_sum fun j hj => s.early_saving (mem_range.mp hj))
  rw [← mul_sum, mul_comm (100000:ℝ)] at he
  have hl := (le_of_mul_le_mul_left he (by positivity)).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 61 ≤ r))
      (fun j hj _ => s.saving_nonneg (mem_range.mp hj)))
  unfold saving at hl
  rw [sum_sub_distrib,← sum_mul, ← Nat.cast_sum, ← log_prod (fun j hj =>
    Nat.cast_ne_zero.mpr (s.step_pos (mem_range.mp hj)).ne'), ← Nat.cast_prod] at hl
  change 100000 ≤ (d:ℝ)*log 2 - log s.level at hl
  have hp : (0:ℝ) < s.level := by exact_mod_cast s.level_pos
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) hp.ne',log_pow,log_pow]
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [Nat.cast_ofNat]
  linarith only [hl,h2]

end Density.Primes.Lists
