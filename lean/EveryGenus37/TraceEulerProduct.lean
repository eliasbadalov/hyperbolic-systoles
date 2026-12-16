import EveryGenus37.TraceEuler
import EveryGenus37.TraceQuatCounts

/-! Cubic bound for the cardinality at the full odd level. -/

namespace EveryGenus37.Trace

open NumberField Finset Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : 𝓞 K}

theorem orderCard_real (P : Ideal (𝓞 K)) [P.IsMaximal] (ho : (2 : 𝓞 K) ∉ P)
    (m : ℕ) :
    (orderCard P b m : ℝ) ≤
      (if b ∈ P then 1 + 1 / (P.absNorm : ℝ) else 1) * (Ideal.absNorm (P ^ m) : ℝ) ^ 3 := by
  have hp : 0 < P.absNorm := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (Ideal.IsMaximal.ne_bot_of_isIntegral_int P))
  have hq : (0 : ℝ) < P.absNorm := by exact_mod_cast hp
  cases m with
  | zero =>
    rw [orderCard_zero, pow_zero, map_one, Nat.cast_one, one_pow, mul_one]
    split
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_rfl
  | succ m =>
    rw [map_pow, Nat.cast_pow, ← pow_mul, mul_comm _ 3]
    have h := orderCard_upper P ho b m
    apply (mul_le_mul_iff_left₀ hq).mp
    by_cases hb : b ∈ P
    · rw [ite_eq_left hb, mul_right_comm, add_mul, one_mul, div_mul_cancel₀ _ hq.ne',
        mul_comm ((P.absNorm : ℝ) + 1)]
      rw [ite_eq_left hb] at h
      exact_mod_cast h
    · rw [ite_eq_right hb, one_mul]
      rw [ite_eq_right hb, add_zero] at h
      exact_mod_cast h

/-- All slots may be included, even the slots at depth zero in a deletion. -/
theorem order_product_bound {ι : Type*} [Fintype ι] (Q : ι → Ideal (𝓞 K))
    [∀ i, (Q i).IsMaximal] (hQ : Function.Injective Q) (ho : ∀ i, (2 : 𝓞 K) ∉ Q i)
    (hpos : 0 < Ideal.absNorm (Ideal.span {b}))
    (hbound : Ideal.absNorm (Ideal.span {b}) ≤ 2 ^ (11184 * finrank ℚ K)) (d : ι → ℕ) :
    ∏ i, orderCard (Q i) b (d i) ≤
      2 ^ (124 * finrank ℚ K) * Ideal.absNorm (∏ i, Q i ^ d i) ^ 3 := by
  let T := univ.filter fun i => b ∈ Q i
  have hbad : ∏ i, (if b ∈ Q i then 1 + 1 / ((Q i).absNorm : ℝ) else 1) ≤
      2 ^ (124 * finrank ℚ K) := by
    have hm : ∀ P ∈ T.image Q, P.IsMaximal := by
      intro P hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      infer_instance
    have he : ∀ P ∈ T.image Q, b ∈ P := by
      intro P hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    have h := bad_euler_bound hm he hpos hbound
    rw [prod_image hQ.injOn, show T = univ.filter (fun i => b ∈ Q i) from rfl,
      prod_filter] at h
    exact h
  have h := prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ)
    (orderCard (Q i) b (d i))) (fun i _ => orderCard_real (Q i) (ho i) (d i))
  rw [prod_mul_distrib, prod_pow] at h
  have hh := h.trans (mul_le_mul_of_nonneg_right hbad (by positivity))
  rw [map_prod]
  exact_mod_cast hh

end EveryGenus37.Trace
