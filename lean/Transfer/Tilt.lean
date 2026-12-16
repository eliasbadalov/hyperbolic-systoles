import Density.ExtraLevel
import Transfer.Narrow

open Finset Density Real NumberField Module
open scoped Classical NumberField
noncomputable section
namespace Transfer

variable {ι : Type*} [Fintype ι]

/-- Rebalance the translated box. The total log volume is unchanged. -/
def tight (i : ι) (n : ℕ) (j : ι) :=
  Real.exp ((floorBits:ℝ)*log 2 + if j = i then ((A:ℝ)-floorBits)*scale n else 0)

omit [Fintype ι] in
theorem tight_pos (i : ι) (n : ℕ) (j : ι) : 0 < tight i n j := exp_pos _

theorem sum_log_tight (i : ι) {n : ℕ} (hn : Fintype.card ι = n) :
    ∑ j, log (tight i n j) = A * scale n := by
  simp only [tight, log_exp, sum_add_distrib, sum_const, card_univ, hn, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  unfold scale
  ring

theorem volume_tight (i : ι) {n : ℕ} (hn : Fintype.card ι = n) :
    (∏ j, tight i n j / 2) = ∏ j, sizeAt i n j / 2 := by
  rw [prod_div_distrib,prod_div_distrib]
  congr 1
  rw [← exp_log (prod_pos (fun j _ => tight_pos i n j)),
    ← exp_log (prod_pos (fun j _ => size_pos i n j)),
    log_prod (fun j _ => (tight_pos i n j).ne'),
    log_prod (fun j _ => (size_pos i n j).ne'),sum_log_tight i hn,sum_log_size i hn]

omit [Fintype ι] in
theorem tight_other (i : ι) (n : ℕ) (j : ι) (h : j ≠ i) : tight i n j = 2^floorBits := by
  rw [tight, ite_eq_right h, add_zero, ← log_pow, exp_log (by positivity)]

omit [Fintype ι] in
theorem tight_first (i : ι) (n : ℕ) :
    (tight i n i)^2 = orbitCutoff n * ((2:ℝ)^floorBits)^2 := by
  have hl : (2714636090840:ℝ) = 4*A-4*floorBits := by rw [A_eq]; norm_num [floorBits]
  rw [tight, ite_eq_left rfl, orbitCutoff, hl, ← exp_nat_mul,
    ← exp_log (by positivity : (0:ℝ) < 2^floorBits), ← exp_nat_mul, log_pow, ← exp_add]
  congr 1
  push_cast
  ring

/-- Exchange archimedean sizes without changing their product.
The factor 15 buys coprimality with the two auxiliary primes. -/
def tilt (i : ι) (n : ℕ) (Y : ℝ) (j : ι) : ℝ :=
  15 * tight i n j * ((if j = i then Y^n else 1) / Y)

omit [Fintype ι] in
theorem tilt_pos (i : ι) (n : ℕ) {Y : ℝ} (hy : 0 < Y) (j : ι) : 0 < tilt i n Y j := by
  unfold tilt
  have := tight_pos i n j
  split <;> positivity

theorem tilt_product (i : ι) {n : ℕ} (hc : Fintype.card ι = n)
    {Y : ℝ} (hy : 0 < Y) :
    ∏ j, tilt i n Y j = 15^n * ∏ j, tight i n j := by
  simp only [tilt,prod_mul_distrib,prod_div_distrib,prod_const,card_univ,hc,
    prod_ite_eq',mem_univ,ite_true,div_self (pow_ne_zero n hy.ne'),mul_one]

theorem tilt_budget (i : ι) {n : ℕ} (hc : Fintype.card ι = n)
    {Y : ℝ} (hy : 0 < Y) {x : ℝ} (h : x < ∏ j, tight i n j / 2) :
    x * 15^n < ∏ j, tilt i n Y j / 2 := by
  rw [prod_div_distrib,tilt_product i hc hy,mul_div_assoc,mul_comm x]
  rw [prod_div_distrib] at h
  exact mul_lt_mul_of_pos_left h (by positivity)

theorem tilt_norm (i : ι) {n : ℕ} (hc : Fintype.card ι = n) {Y : ℝ} (hy : 0 < Y)
    (f : ι → ℝ) (hf : ∀ j, tilt i n Y j < f j ∧ f j < 2 * tilt i n Y j) :
    A * scale n ≤ log (∏ j, f j) ∧ log (∏ j, f j) ≤ ((A:ℝ)+5) * scale n := by
  have hp j := (tilt_pos i n hy j).trans (hf j).1
  have hQ : 0 < ∏ j, tight i n j := prod_pos fun j _ => tight_pos i n j
  have ht : log (∏ j, tight i n j) = A * scale n := by
    rw [log_prod (fun j _ => (tight_pos i n j).ne'),sum_log_tight i hc]
  constructor
  · rw [← ht]
    apply log_le_log hQ
    refine le_trans ?_ (prod_le_prod₀ (fun j _ => (tilt_pos i n hy j).le)
      (fun j _ => (hf j).1.le))
    rw [tilt_product i hc hy]
    exact le_mul_of_one_le_left hQ.le (one_le_pow₀ (by norm_num))
  · have hle : (∏ j, f j) ≤ 2^(5*n) * ∏ j, tight i n j := by
      refine (prod_le_prod₀ (fun j _ => (hp j).le) (fun j _ => (hf j).2.le)).trans ?_
      rw [prod_mul_distrib,prod_const,card_univ,hc,tilt_product i hc hy,← mul_assoc,← mul_pow,pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hQ.le
    apply (log_le_log (prod_pos fun j _ => hp j) hle).trans
    rw [log_mul (by positivity) hQ.ne',log_pow,ht,scale]
    push_cast
    exact le_of_eq (by ring)

omit [Fintype ι] in
theorem tilt_gain (i : ι) (n : ℕ) {Y y : ℝ} (hy : 0 < Y) (h : Y ≤ y)
    (f : ι → ℝ) (hf : ∀ j, tilt i n Y j < f j) :
    orbitCutoff n * (Y^n)^2 * ((2:ℝ)^floorBits)^2 ≤ (y * f i)^2 ∧
    ∀ j, j ≠ i → (2:ℝ)^floorBits ≤ y * f j := by
  have he (j : ι) : tight i n j * (if j = i then Y^n else 1) ≤ y * f j := by
    have hp := tight_pos i n j
    have hd := mul_le_mul h (hf j).le (tilt_pos i n hy j).le (hy.le.trans h)
    apply le_trans _ hd
    rw [tilt,← mul_div_assoc,mul_div_cancel₀ _ hy.ne']
    split <;> nlinarith [mul_pos hp (pow_pos hy n)]
  constructor
  · have hi := he i
    rw [ite_eq_left rfl] at hi
    rw [mul_right_comm,← tight_first i,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (tight_pos _ _ _).le (pow_pos hy _).le) hi _
  · intro j hj
    simpa only [ite_eq_right hj,mul_one,tight_other i n j hj] using he j

end Transfer
