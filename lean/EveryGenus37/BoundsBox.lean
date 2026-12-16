import EveryGenus37.BoundsReal

/-! The box for the single denominator. The index set I consists of the
compact coordinates only. W is the distinguished coordinate of N. -/
noncomputable section
namespace EveryGenus37.Bounds
open Real Finset

def compactN (a : ℝ) := a * 2 ^ 54
def wideM (n : ℕ) (a d v : ℝ) :=
  (2 : ℝ) ^ ((n : ℝ) * v) / (compactN a / d) ^ (n - 1)

theorem compact_cap {a : ℝ} (ha : a ^ 2 = 4 * (2 : ℝ) ^ 240 / 3) :
    1001 / 1000 * compactN a < 2 ^ 176 := by
  have h : a ≤ (2 : ℝ) ^ 121 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [ha]
    norm_num
  unfold compactN
  linarith only [h]

theorem deleted_compact {a x q : ℝ} (ha : 0 < a) (hx : compactN a ≤ x)
    (hq : 0 < q) (hq' : q ≤ 2 ^ 54) : a ≤ x / q :=
  (le_div_iff₀ hq).mpr ((mul_le_mul_of_nonneg_left hq' ha.le).trans hx)

theorem halfwidth {a d : ℝ} :
    (1001 / 1000 * compactN a / d - compactN a / d) / 2 =
    (compactN a / d) / 2000 := by ring

theorem wide_pos {n : ℕ} {a d v : ℝ} (ha : 0 < a) (hd : 0 < d) :
    0 < wideM n a d v := by unfold wideM compactN; positivity

theorem corner {n : ℕ} {a d t ν : ℝ} (hn : 0 < n) (ha : 0 < a) (hd : 0 < d)
    (mark : log d = ν * log 2) :
    log (d * wideM n a d (t + 200 - ν)) + ((n : ℝ) - 1) * log (compactN a) =
      (t + 200) * (n * log 2) := by
  have hc : 0 < compactN a := by unfold compactN; positivity
  rw [log_mul hd.ne' (wide_pos ha hd).ne']
  unfold wideM
  rw [log_div (by positivity) (by positivity), log_rpow (by norm_num), log_pow,
      log_div hc.ne' hd.ne', Nat.cast_sub hn, Nat.cast_one, mark]
  ring

variable {ι : Type*} [Fintype ι] {n : ℕ} {a d t ν W : ℝ} {X : ι → ℝ}

theorem box_norm (hn : Fintype.card ι + 1 = n)
    (ha : 0 < a) (hd : 0 < d) (mark : log d = ν * log 2)
    (wide : d * wideM n a d (t + 200 - ν) ≤ W)
    (wide' : W ≤ 2 * (d * wideM n a d (t + 200 - ν)))
    (compact : ∀ i, compactN a ≤ X i)
    (compact' : ∀ i, X i ≤ 1001 / 1000 * compactN a) :
    t + 200 ≤ bits n (W * ∏ i, X i) ∧ bits n (W * ∏ i, X i) ≤ t + 201 := by
  have hp : 0 < n := by omega
  have card : (Fintype.card ι : ℝ) = n - 1 := by
    rw [← hn, Nat.cast_add, Nat.cast_one]; ring
  have hc : 0 < compactN a := by unfold compactN; positivity
  have hx (i : ι) := hc.trans_le (compact i)
  have hY : 0 < d * wideM n a d (t + 200 - ν) := mul_pos hd (wide_pos ha hd)
  have hw := hY.trans_le wide
  have wl := log_le_log hY wide
  have wu := log_le_log hw wide'
  rw [log_mul (by norm_num) hY.ne'] at wu
  have cl : ∑ _i : ι, log (compactN a) ≤ ∑ i, log (X i) :=
    sum_le_sum fun i _ => log_le_log hc (compact i)
  have cu : ∑ i, log (X i) ≤ ∑ _i : ι, (log 2 + log (compactN a)) := by
    apply sum_le_sum
    intro i _
    rw [← log_mul (by norm_num) hc.ne']
    exact log_le_log (hx i) (by linarith [compact' i])
  simp only [sum_const, card_univ, nsmul_eq_mul, card] at cl cu
  have cy := corner (t := t) hp ha hd mark
  unfold bits
  rw [le_div_iff₀ (units hp), div_le_iff₀ (units hp), log_mul hw.ne'
      (prod_pos fun i _ => hx i).ne', log_prod (fun i _ => (hx i).ne')]
  constructor <;> linarith only [cy, wl, wu, cl, cu]

theorem place_bound {q : ℝ} (hn : Fintype.card ι + 1 = n)
    (ha : 0 < a) (hsq : a ^ 2 = 4 * (2 : ℝ) ^ 240 / 3)
    (hw : 0 < W) (compact : ∀ i, compactN a ≤ X i)
    (compact' : ∀ i, X i ≤ 1001 / 1000 * compactN a)
    (vol : t + 200 ≤ bits n (W * ∏ i, X i))
    (hq : 0 < q) (hq' : q ≤ 2 ^ 54) :
    (n * t + 24 * n - 54) * log 2 ≤ log (W / q) := by
  have hp : 0 < n := by omega
  have card : (Fintype.card ι : ℝ) = n - 1 := by
    rw [← hn, Nat.cast_add, Nat.cast_one]; ring
  have hc : 0 < compactN a := by unfold compactN; positivity
  have hx (i : ι) := hc.trans_le (compact i)
  have cap : ∑ i, log (X i) ≤ ∑ _i : ι, log ((2 : ℝ) ^ 176) :=
    sum_le_sum fun i _ => log_le_log (hx i) ((compact' i).trans (compact_cap hsq).le)
  have cost := log_le_log hq hq'
  simp only [sum_const, card_univ, nsmul_eq_mul, card, log_pow] at cap cost
  push_cast at cap cost
  unfold bits at vol
  rw [le_div_iff₀ (units hp), log_mul hw.ne' (prod_pos fun i _ => hx i).ne',
      log_prod (fun i _ => (hx i).ne')] at vol
  rw [log_div hw.ne' hq.ne']
  linarith only [vol, cap, cost, logTwo]

theorem donor_place {g N : ℝ} (hn : 3 ≤ n) (l : 28300000 ≤ level n g)
    (hN : 0 < N) (place : (n * level n g + 24 * n - 54) * log 2 ≤ log N) :
    2 ≤ N ∧ alpha * log g + 1 ≤ 4 * log N := by
  refine ⟨(log_le_log_iff (by norm_num) hN).mp ?_, donor_length hn place⟩
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have b : 1 ≤ n * level n g + 24 * n - 54 := by nlinarith
  exact (one_mul (log 2)) ▸ (mul_le_mul_of_nonneg_right b logTwo.le).trans place

end EveryGenus37.Bounds
