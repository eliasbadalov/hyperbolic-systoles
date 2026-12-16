import Density.Box
import Density.Arch

open Real NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density

variable {ι : Type*} [Fintype ι]

def sizeAt (i : ι) (n : ℕ) (j : ι) :=
  Real.exp ((B:ℝ)*log 2 + if j = i then ((A:ℝ)-B)*scale n else 0)

omit [Fintype ι] in
theorem size_pos (i : ι) (n : ℕ) (j : ι) : 0 < sizeAt i n j := exp_pos _

theorem sum_log_size (i : ι) {n : ℕ} (hn : Fintype.card ι = n) :
    ∑ j, log (sizeAt i n j) = A * scale n := by
  simp only [sizeAt, log_exp, sum_add_distrib, sum_const, card_univ, hn, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  unfold scale
  ring

omit [Fintype ι] in
theorem size_other (i : ι) (n : ℕ) (j : ι) (h : j ≠ i) : sizeAt i n j = 2^B := by
  rw [sizeAt, ite_eq_right h, add_zero, ← log_pow, exp_log (by positivity)]

omit [Fintype ι] in
theorem size_first (i : ι) (n : ℕ) :
    (sizeAt i n i)^2 = cutoff n * ((2:ℝ)^B)^2 := by
  have hl : (L:ℝ) = 4*A-4*B := by rw [L_eq, A_eq, B_eq]; norm_num
  rw [sizeAt, ite_eq_left rfl, cutoff, hl, ← exp_nat_mul, ← exp_log (by positivity : (0:ℝ) < 2^B),
    ← exp_nat_mul, log_pow, ← exp_add]
  congr 1
  push_cast
  ring

theorem box_budget {n : ℕ} (hn : 0 < n) (i : ι) (hc : Fintype.card ι = n)
    {Δ D : ℝ} (hΔ : 0 < Δ) (hD : 0 < D)
    (hδ : Δ ≤ (2:ℝ)^(C*n)) (hd : D ≤ (2:ℝ)^d) :
    2 * (4:ℝ)^n * Δ * (2*D^3)^n < ∏ j, sizeAt i n j / 2 := by
  have hu := log_le_log hΔ hδ
  have hv := log_le_log hD hd
  rw [log_pow, Nat.cast_mul, mul_assoc, ← scale] at hu
  rw [log_pow] at hv
  have hpos := scale_pos hn
  have hlog : log 2 ≤ scale n :=
    le_mul_of_one_le_left (log_pos (by norm_num)).le (by exact_mod_cast hn)
  have hprod : ∀ j, 0 < sizeAt i n j / 2 := fun j => half_pos (size_pos i n j)
  apply (log_lt_log_iff (by positivity) (prod_pos (fun j _ => hprod j))).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hΔ.ne',
    log_mul (by norm_num) (by positivity), log_pow, log_pow, log_mul (by norm_num)
    (by positivity), log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat,
    log_prod (fun j _ => (hprod j).ne')]
  simp_rw [log_div (size_pos i n _).ne' (by norm_num : (2:ℝ) ≠ 0)]
  rw [sum_sub_distrib, sum_log_size i hc, sum_const, card_univ, hc, nsmul_eq_mul]
  have he : (A:ℝ) = 3*d+C+6 := by unfold A; push_cast; rfl
  have hnv := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)
  rw [he, Nat.cast_ofNat]
  unfold scale at *
  linarith only [hu, hnv, hlog, hpos]

theorem log_norm_bounds (i : ι) {n : ℕ} (hc : Fintype.card ι = n)
    (f : ι → ℝ) (hf : ∀ j, sizeAt i n j < f j ∧ f j < 2*sizeAt i n j) :
    (A:ℝ)*scale n ≤ log (∏ j, f j) ∧ log (∏ j, f j) ≤ ((A:ℝ)+1)*scale n := by
  have pos (j : ι) := (size_pos i n j).trans (hf j).1
  rw [log_prod (fun j _ => (pos j).ne')]
  constructor
  · rw [← sum_log_size i hc]
    exact sum_le_sum (fun j _ => log_le_log (size_pos i n j) (hf j).1.le)
  · refine (sum_le_sum (s := univ) (fun j _ => log_le_log (pos j) (hf j).2.le)).trans ?_
    simp_rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (size_pos i n _).ne']
    rw [sum_add_distrib, sum_log_size i hc, sum_const, card_univ, hc, nsmul_eq_mul, scale]
    exact le_of_eq (by ring)

end Density
