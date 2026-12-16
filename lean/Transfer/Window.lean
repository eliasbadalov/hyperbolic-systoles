import Density.Margin
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Density Real Filter
namespace Transfer

/-- Work in natural logarithms. The bounds are multiples of n log 2. -/
structure Window (g n m : ℕ) : Prop where
  positive : 0 < n
  genus : 2 ≤ g
  low : 7400000000000 * scale n ≤ log g
  high : log g < 14800000000000 * scale n
  fit : 2035948224039 * scale n + 3 * m * (n:ℝ) * log 3 ≤ log g
  next : log g < 2035948224039 * scale n + 3 * ((m:ℝ)+1) * n * log 3

theorem select_level {g n : ℕ} (hn : 0 < n) (hg : 2 ≤ g)
    (hl : 7400000000000 * scale n ≤ log g)
    (hh : log g < 14800000000000 * scale n) :
    ∃ m, Window g n m := by
  let q := (log g - 2035948224039 * scale n) / (3 * n * log 3)
  have hd : 0 < 3 * (n:ℝ) * log 3 := by have := log_pos (by norm_num : (1:ℝ) < 3); positivity
  have hq : 0 ≤ q := div_nonneg (by linarith [scale_pos hn]) hd.le
  have h₁ := (le_div_iff₀ hd).mp (Nat.floor_le hq)
  have h₂ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one q)
  exact ⟨⌊q⌋₊,hn,hg,hl,hh,by linarith,by linarith⟩

theorem windows (b : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∃ (j m : ℕ), b ≤ j ∧ Window g (2^(j+1)) m := by
  have ht : Tendsto (fun g : ℕ => log g) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let c : ℝ := 7400000000000 * log 2
  have hc : 0 < c := by unfold c; have := log_pos (by norm_num : (1:ℝ) < 2); positivity
  filter_upwards [ht.eventually (eventually_ge_atTop (2^(b+1) * c)),
    eventually_ge_atTop 2] with g h hg
  have h₁ : (2:ℝ)^(b+1) ≤ log g / c := (le_div_iff₀ hc).mpr h
  obtain ⟨e,he,he'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans h₁) (by norm_num : (1:ℝ) < 2)
  have hb : b+1 < e+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (h₁.trans_lt he')
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  rw [le_div_iff₀ hc,Nat.succ_eq_add_one] at he
  rw [div_lt_iff₀ hc,pow_succ _ (j+1)] at he'
  unfold c at he he'
  obtain ⟨m,hm⟩ := select_level (n := 2^(j+1)) (by positivity) hg
    (by unfold scale; push_cast; linarith) (by unfold scale; push_cast; linarith)
  exact ⟨j,m,by omega,hm⟩

variable {g n m : ℕ}

theorem Window.level_size (w : Window g n m) :
    800000000000 ≤ m ∧ m ≤ 7400000000000 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast w.positive
  have hs := scale_pos w.positive
  have h₃ : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have h₄ : log 3 ≤ 2 * log 2 := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by norm_num : (0:ℝ) < 3)
      (by norm_num : (3:ℝ) ≤ 2^2)
  have hlow : 800000000000 * scale n ≤ (m:ℝ)*scale n := by
    have hm := mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ ((m:ℝ)+1) * n by positivity)
    have hl := w.low
    have hw := w.next
    unfold scale at *
    linarith
  have hhigh : (m:ℝ) * scale n ≤ 7400000000000 * scale n := by
    have hm := mul_le_mul_of_nonneg_left h₃.le (show 0 ≤ (m:ℝ) * n by positivity)
    have hu := w.high
    have hw := w.fit
    unfold scale at *
    linarith
  exact ⟨by exact_mod_cast (mul_le_mul_iff_left₀ hs).mp hlow,
    by exact_mod_cast (mul_le_mul_iff_left₀ hs).mp hhigh⟩

end Transfer
