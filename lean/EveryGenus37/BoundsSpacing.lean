import EveryGenus37.BoundsSampling
import EveryGenus37.BoundsBox

/-! Additional modulus 6 at every embedding and half the geometric
halfwidth reserved for the finite sampling bump. -/
noncomputable section
namespace EveryGenus37.Bounds
open Filter Real
theorem spacing_six (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ v R W Δ M : ℝ,
      R + 20 ≤ v → (2 : ℝ) ^ ((n : ℝ) * v) / 4000 ^ n ≤ W →
      0 < Δ → Δ ≤ (2 : ℝ) ^ ((n : ℝ) * R) →
      0 < M → M ≤ C * 2 ^ 432 * 6 ^ n → (12 : ℝ) ^ n ≤ W / (Δ * M) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop (C * 2 ^ 432))] with n hn
  intro v R W Δ M hv hw hd hd' hm hm'
  apply (le_div_iff₀ (mul_pos hd hm)).2
  apply le_trans _ hw
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4000 ^ n)).2
  have bm := hm'.trans (mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ 6 ^ n))
  have exp := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n))
  rw [mul_add, rpow_add (by norm_num), mul_comm (n : ℝ) 20,
    rpow_mul_natCast (by norm_num)] at exp
  refine le_trans ?_ exp
  calc
    _ = Δ * (12 ^ n * M * 4000 ^ n) := by ring
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) * (12 ^ n * ((2 : ℝ) ^ n * 6 ^ n) * 4000 ^ n) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

theorem halfwidth_volume {n : ℕ} {a d v : ℝ} (hn : 0 < n) (ha : 0 < a) (hd : 0 < d) :
    (2 : ℝ) ^ ((n : ℝ) * v) / 4000 ^ n ≤
      wideM n a d v / 4 * (compactN a / d / 4000) ^ (n - 1) := by
  have hc : 0 < compactN a / d := by unfold compactN; positivity
  have hw := wide_pos (n := n) (v := v) ha hd
  have h : wideM n a d v * (compactN a / d) ^ (n-1) = 2 ^ ((n : ℝ) * v) :=
    div_mul_cancel₀ _ (by positivity)
  rw [← h, div_pow (compactN a / d) 4000, show (4000 : ℝ) ^ n = 4000 ^ (n-1) * 4000 by
    rw [← pow_succ, Nat.sub_add_cancel hn]]
  have hn' : 0 < (compactN a / d) ^ (n - 1) := by positivity
  generalize wideM n a d v = y at hw ⊢
  generalize (compactN a / d) ^ (n - 1) = x at hn' ⊢
  field_simp
  norm_num

end EveryGenus37.Bounds
