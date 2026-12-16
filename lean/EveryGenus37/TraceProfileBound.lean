import EveryGenus37.TraceEulerProduct
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! From the parameter norm and detector degree to the index budget. -/

namespace EveryGenus37.Trace

open NumberField Module

variable {K : Type} [Field K] [NumberField K]

theorem order_parameter_bound {r : ℕ} (hr : r ≤ 22366)
    (hd : (discr K).natAbs ≤ 2 ^ (r * finrank ℚ K)) {b : 𝓞 K}
    (hb : (Ideal.absNorm (Ideal.span {b}) : ℝ) ≤
      2 ^ finrank ℚ K * Real.sqrt (discr K).natAbs) :
    Ideal.absNorm (Ideal.span {b}) ≤ 2 ^ (11184 * finrank ℚ K) := by
  have h : Real.sqrt (discr K).natAbs ≤ 2 ^ (11183 * finrank ℚ K) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [Real.sq_sqrt (by positivity), ← pow_mul]
    have hm : r * finrank ℚ K ≤ 11183 * finrank ℚ K * 2 :=
      (Nat.mul_le_mul_right _ hr).trans_eq (by ring)
    exact_mod_cast hd.trans (Nat.pow_le_pow_right (by decide) hm)
  have ht := hb.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← pow_add, show finrank ℚ K + 11183 * finrank ℚ K = 11184 * finrank ℚ K by omega] at ht
  exact_mod_cast ht

theorem detector_cost {r n : ℕ} (h : 162 * r ≤ n) (D : Ideal (𝓞 K))
    (hd : D.absNorm ≤ 2 ^ (54 * r)) : D.absNorm ^ 3 ≤ 2 ^ n := by
  refine (Nat.pow_le_pow_left hd 3).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem order_profile_bound {ι : Type*} [Fintype ι] (Q : ι → Ideal (𝓞 K))
    [∀ i, (Q i).IsMaximal] (hQ : Function.Injective Q) (ho : ∀ i, (2 : 𝓞 K) ∉ Q i)
    {r : ℕ} (hr : r ≤ 22366) (hd : (discr K).natAbs ≤ 2 ^ (r * finrank ℚ K))
    {b : 𝓞 K} (hb0 : b ≠ 0) (hb : (Ideal.absNorm (Ideal.span {b}) : ℝ) ≤
      2 ^ finrank ℚ K * Real.sqrt (discr K).natAbs)
    (d : ι → ℕ) {N : 𝓞 K} {D : Ideal (𝓞 K)} (hfact : (∏ i, Q i ^ d i) = Ideal.span {N} * D)
    (hdet : D.absNorm ^ 3 ≤ 2 ^ finrank ℚ K) :
    ∏ i, orderCard (Q i) b (d i) ≤
      2 ^ (125 * finrank ℚ K) * Ideal.absNorm (Ideal.span {N}) ^ 3 := by
  have hpos : 0 < Ideal.absNorm (Ideal.span {b}) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hb0))
  have h := order_product_bound Q hQ ho hpos (order_parameter_bound hr hd hb) d
  rw [hfact, map_mul, mul_pow, mul_comm (_ ^ 3) (D.absNorm ^ 3), ← mul_assoc] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  refine (Nat.mul_le_mul_left _ hdet).trans_eq ?_
  rw [← pow_add, show 124 * finrank ℚ K + finrank ℚ K = 125 * finrank ℚ K by omega]

end EveryGenus37.Trace
