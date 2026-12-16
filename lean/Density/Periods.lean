import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical
noncomputable section
namespace Density.Primes

def hit {p : ℕ} (x : ZMod p) : ℝ := if IsSquare x then 0 else 1
def μ (p : ℕ) : ℝ := ((p : ℝ) - 1) / (2*p)
def centered (P p : ℕ) (x : ZMod p) := hit ((P:ZMod p)*x) - μ p

theorem hit_sum (p : ℕ) [hp : Fact p.Prime] (ho : 2 < p) :
    (∑ x : ZMod p, hit x) = ((p:ℝ)-1)/2 := by
  have hz : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hchar : ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℝ) = 0 := by
    exact_mod_cast (quadraticChar_sum_zero (F := ZMod p) hz)
  have h (x : ZMod p) : 2 * hit x =
      1 - (if x = 0 then 1 else 0) - (quadraticChar (ZMod p) x : ℝ) := by
    by_cases hx : x = 0
    · subst x
      simp [hit, IsSquare.zero]
    by_cases hs : IsSquare x
    · simp [hit, hs, hx, (quadraticChar_one_iff_isSquare hx).mpr hs]
    · simp [hit, hs, hx, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
      norm_num
  have ht := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, hchar] at ht
  simp [ZMod.card] at ht
  linarith

theorem centered_sum (P p : ℕ) [Fact p.Prime] (ho : 2 < p) (hP : ¬ p ∣ P) :
    ∑ x : ZMod p, centered P p x = 0 := by
  have hn : (P : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff P p).mp hP
  have he : (∑ x : ZMod p, hit ((P:ZMod p)*x)) = ∑ x : ZMod p, hit x :=
    Equiv.sum_comp (Equiv.mulLeft₀ (P : ZMod p) hn) hit
  unfold centered
  rw [sum_sub_distrib, he, hit_sum p ho, sum_const, card_univ, ZMod.card, nsmul_eq_mul, μ]
  have hp : (p:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem centered_abs_le (P p : ℕ) (hp : 2 < p) (x : ZMod p) :
    |centered P p x| ≤ 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hl : 0 ≤ μ p := div_nonneg (by linarith) (by linarith)
  have hu : μ p ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < 2*p)).mpr (by linarith)
  unfold centered hit
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem sum_cast_range {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    ∑ i ∈ range m, f i = ∑ x : ZMod m, f x := by
  refine sum_bij (fun i _ => (i : ZMod m)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at hval
  · intro x _
    exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

/-- The incomplete last period costs at most the modulus. -/
theorem partial_period {m : ℕ} [NeZero m] (f : ZMod m → ℝ)
    (hz : ∑ x, f x = 0) (hb : ∀ x, |f x| ≤ 1) (H : ℕ) :
    |∑ i ∈ range H, f i| ≤ m := by
  have full (k : ℕ) : ∑ i ∈ range (m*k), f i = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      exact (sum_cast_range f).trans hz
  conv_lhs => rw [← Nat.div_add_mod H m, sum_range_add, full, zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hb _)).trans ?_)
  simpa using (show ((H % m : ℕ):ℝ) ≤ m by exact_mod_cast (Nat.mod_lt H (NeZero.pos m)).le)

theorem covariance (P p q H : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : 2 < p) (hq : 2 < q)
    (hc : p.Coprime q) (hP : ¬ p ∣ P) :
    |∑ i ∈ range H, centered P p i * centered P q i| ≤ (p:ℝ)*q := by
  let e := ZMod.chineseRemainder hc
  let f (x : ZMod p × ZMod q) := centered P p x.1 * centered P q x.2
  have hz : ∑ x, f (e x) = 0 := by
    refine (Equiv.sum_comp e.toEquiv f).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [f, ← mul_sum, ← sum_mul, centered_sum P p hp hP, zero_mul]
  have hb (x : ZMod (p*q)) : |f (e x)| ≤ 1 := by
    unfold f
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (centered_abs_le P p hp _) (abs_nonneg _)).trans
      (by rw [one_mul]; exact centered_abs_le P q hq _)
  simpa only [map_natCast, Prod.fst_natCast, Prod.snd_natCast, f, Nat.cast_mul] using
    partial_period (fun x => f (e x)) hz hb H

end Density.Primes
