import Density.PrimeSlots
import Mathlib.Tactic.Linarith

/-! Total cost of the local correction factors for the order (-1,b). -/

namespace EveryGenus37.Trace

open NumberField Finset Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem small_ideal_count {S : Finset (Ideal (𝓞 K))} (hmax : ∀ P ∈ S, P.IsMaximal)
    (hsmall : ∀ P ∈ S, P.absNorm < 64) : S.card ≤ 64 * finrank ℚ K := by
  let f : S → Fin 64 × Fin (finrank ℚ K) := fun P =>
    (⟨P.val.absNorm, hsmall _ P.prop⟩, Density.Zeta.slot P.val)
  have hi : Function.Injective f := by
    intro P Q e
    have hn : P.val.absNorm = Q.val.absNorm :=
      congrArg (fun z : Fin 64 × Fin (finrank ℚ K) => z.1.val) e
    exact Subtype.ext (Density.Zeta.slot_injective (hmax _ P.prop) (hmax _ Q.prop)
      (congrArg Prod.snd e) (by rw [← hn]; exact Nat.minFac_dvd _))
  simpa using Fintype.card_le_of_injective f hi

theorem large_bad_count {b : 𝓞 K} {S : Finset (Ideal (𝓞 K))}
    (hmax : ∀ P ∈ S, P.IsMaximal) (hmem : ∀ P ∈ S, b ∈ P)
    (hpos : 0 < Ideal.absNorm (Ideal.span {b}))
    (hbound : Ideal.absNorm (Ideal.span {b}) ≤ 2 ^ (11184 * finrank ℚ K))
    (hlarge : ∀ P ∈ S, 64 ≤ P.absNorm) : S.card ≤ 1864 * finrank ℚ K := by
  have hle : Ideal.span {b} ≤ ∏ P ∈ S, P := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · exact le_iInf₂ fun P hP => (Ideal.span_singleton_le_iff_mem _).mpr (hmem _ hP)
    intro P hP Q hQ hne
    have hP' := hmax P hP
    have hQ' := hmax Q hQ
    exact Ideal.isCoprime_of_isMaximal hne
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod] at hd
  have h : (64 : ℕ) ^ S.card ≤ 2 ^ (11184 * finrank ℚ K) := by
    rw [← prod_const]
    exact (prod_le_prod₀ (fun _ _ => Nat.zero_le _) hlarge).trans
      ((Nat.le_of_dvd hpos hd).trans hbound)
  rw [show 64 = (2 : ℕ) ^ 6 by decide, ← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  omega

private theorem large_cost {m n : ℕ} (hm : m ≤ 1864 * n) :
    ((65 : ℝ) / 64) ^ m ≤ 2 ^ (60 * n) := by
  apply le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity)
  rw [← pow_mul, mul_comm m 32, pow_mul, ← pow_mul (2 : ℝ)]
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : ((65 : ℝ) / 64) ^ 32 ≤ 2) m).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The correction depends only on distinct primes. Repeated powers of
the level and the residue characteristics contribute no further cost. -/
theorem bad_euler_bound {b : 𝓞 K} {S : Finset (Ideal (𝓞 K))}
    (hmax : ∀ P ∈ S, P.IsMaximal) (hmem : ∀ P ∈ S, b ∈ P)
    (hpos : 0 < Ideal.absNorm (Ideal.span {b}))
    (hbound : Ideal.absNorm (Ideal.span {b}) ≤ 2 ^ (11184 * finrank ℚ K)) :
    ∏ P ∈ S, (1 + 1 / (P.absNorm : ℝ)) ≤ 2 ^ (124 * finrank ℚ K) := by
  let T := S.filter fun P => P.absNorm < 64
  let U := S.filter fun P => ¬P.absNorm < 64
  have hT := small_ideal_count (S := T)
    (fun P h => hmax P (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hU := large_bad_count (S := U) (fun P h => hmax P (mem_filter.mp h).1)
    (fun P h => hmem P (mem_filter.mp h).1) hpos hbound
    (fun _ h => le_of_not_gt (mem_filter.mp h).2)
  have ht : ∏ P ∈ T, (1 + 1 / (P.absNorm : ℝ)) ≤ 2 ^ (64 * finrank ℚ K) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hT)
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun P hP => ?_
    have hp := hmax P (mem_filter.mp hP).1
    have hn : 0 < P.absNorm := Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp (Ideal.IsMaximal.ne_bot_of_isIntegral_int P))
    have hq : (1 : ℝ) ≤ P.absNorm := by exact_mod_cast hn
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hq]
  have hu : ∏ P ∈ U, (1 + 1 / (P.absNorm : ℝ)) ≤ 2 ^ (60 * finrank ℚ K) := by
    refine le_trans ?_ (large_cost hU)
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun P hP => ?_
    have hn : 64 ≤ P.absNorm := le_of_not_gt (mem_filter.mp hP).2
    have hq : (64 : ℝ) ≤ P.absNorm := by exact_mod_cast hn
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) hq]
  rw [← prod_filter_mul_prod_filter_not S (fun P => P.absNorm < 64),
    show 124 * finrank ℚ K = 64 * finrank ℚ K + 60 * finrank ℚ K by omega, pow_add]
  exact mul_le_mul ht hu (by positivity) (by positivity)

end EveryGenus37.Trace
