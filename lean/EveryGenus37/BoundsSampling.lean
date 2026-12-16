import EveryGenus37.BoundsReal
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform numerical bounds for affine box sampling. The conditioning
factor C can be arbitrarily large but does not increase with n. -/
noncomputable section
namespace EveryGenus37.Bounds
open Filter Real

theorem spacing (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ v R W Δ M : ℝ,
      R + 20 ≤ v → (2 : ℝ) ^ ((n : ℝ) * v) / 2000 ^ n ≤ W →
      0 < Δ → Δ ≤ (2 : ℝ) ^ ((n : ℝ) * R) →
      0 < M → M ≤ C * 2 ^ 432 → (12 : ℝ) ^ n ≤ W / (Δ * M) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop (C * 2 ^ 432))] with n hn
  intro v R W Δ M hv hw hd hd' hm hm'
  apply (le_div_iff₀ (mul_pos hd hm)).2
  apply le_trans _ hw
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2000 ^ n)).2
  have bm := hm'.trans hn
  have exp := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n))
  rw [mul_add, rpow_add (by norm_num), mul_comm (n : ℝ) 20,
    rpow_mul_natCast (by norm_num)] at exp
  refine le_trans ?_ exp
  calc
    _ = Δ * (12 ^ n * M * 2000 ^ n) := by ring
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) * (12 ^ n * (2 : ℝ) ^ n * 2000 ^ n) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

theorem fourier_tail {n : ℕ} {E S : ℝ} (h : E ≤ S / ((12 : ℝ) ^ n) ^ 2)
    (s : S ≤ 6 ^ n) : E ≤ (1 / 24 : ℝ) ^ n := by
  apply h.trans
  rw [← pow_mul, mul_comm n, pow_mul, div_pow]
  calc
    _ ≤ (6 : ℝ) ^ n / (12 ^ 2) ^ n := by gcongr
    _ = _ := by rw [← div_pow, ← div_pow]; norm_num

theorem conditioned {x y ε : ℝ} (hx : |x - 1| ≤ ε) (hy : |y - 1| ≤ ε)
    (he : ε ≤ 1 / 3) : |x / y - 1| ≤ 3 * ε := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,d⟩ := abs_le.mp hy
  have hp : 0 < y := by linarith
  have hn := (abs_nonneg _).trans hx
  have h : 2 / 3 ≤ y := by linarith
  have gain := mul_le_mul_of_nonneg_left h hn
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

theorem small_error {n : ℕ} (hn : 7 ≤ n) {x y : ℝ}
    (hx : |x - 1| ≤ (1 / 24 : ℝ) ^ n)
    (hy : |y - 1| ≤ (1 / 24 : ℝ) ^ n) : |x / y - 1| ≤ 1 / 100000000 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 24) (by norm_num) hn
  norm_num at h
  exact (conditioned hx hy (by linarith)).trans (by linarith)

theorem unmatched_small {m Q ε : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 2 ^ 108)
    (hq : 2 ^ 32 ≤ Q) (he' : ε ≤ 1 / 100000000) :
    m / (2 * √((2 : ℝ) ^ 240)) * √(1 + ε) + √ε + (1 + ε) / Q < 1 / 1000 := by
  have a : √((2 : ℝ) ^ 240) = 2 ^ 120 := by
    rw [show (240 : ℕ) = 120 * 2 by decide, pow_mul, sqrt_sq (by positivity)]
  have b : √(1 + ε) ≤ 2 := by
    rw [sqrt_le_iff]
    constructor <;> linarith
  have c : √ε ≤ 1 / 10000 := by
    rw [sqrt_le_iff]
    constructor <;> linarith
  have d : (1 + ε) / Q ≤ 1 / 1000000 := by
    rw [div_le_iff₀ (by linarith : 0 < Q)]
    linarith
  rw [a]
  have f := mul_le_mul_of_nonneg_left b (show 0 ≤ m / (2 * 2 ^ 120) by positivity)
  linarith only [hm', c, d, f]

end EveryGenus37.Bounds
