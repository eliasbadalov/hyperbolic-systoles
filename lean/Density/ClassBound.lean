import Density.Zeta
import Density.Schedule
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

open NumberField Module Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

namespace Density.Tower
open Zeta

variable {k : Type} [Field k] [NumberField k]

theorem class_bound_of_reps (N : ℕ)
    (h : ∀ c : ClassGroup (𝓞 k), ∃ I : (Ideal (𝓞 k))⁰, ClassGroup.mk0 I = c ∧
      (I : Ideal (𝓞 k)).absNorm < N) :
    Nat.card (ClassGroup (𝓞 k)) ≤ N ^ finrank ℚ k := by
  classical
  choose I hI hN using h
  let v := fun c => coords (normalizedFactors (I c).val)
  have hn (c) : (I c).val ≠ 0 := nonZeroDivisors.ne_zero (I c).prop
  have hv (c) : ∏ i, v c i = (I c).val.absNorm := by
    unfold v
    rw [coords_prod,Ideal.prod_normalizedFactors_eq_self (hn c)]
  have hlt (c i) : v c i < N := by
    have hd := dvd_prod_of_mem (v c) (mem_univ i)
    rw [hv] at hd
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors (I c))) hd).trans_lt (hN c)
  let code := fun c i => (⟨v c i,hlt c i⟩ : Fin N)
  have hi : Function.Injective code := by
    intro c d he
    have hcd : v c = v d := funext fun i => congrArg Fin.val (congrFun he i)
    have hp := congrArg Multiset.prod (coords_inj (max_factors _) (max_factors _) hcd)
    rw [Ideal.prod_normalizedFactors_eq_self (hn c),Ideal.prod_normalizedFactors_eq_self (hn d)] at hp
    rw [← hI c,← hI d,show I c = I d from Subtype.ext hp]
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective code hi

set_option exponentiation.threshold 500000 in
theorem class_bound [IsTotallyReal k] (hk : finrank ℚ k = 2)
    (hd : (discr k).natAbs ≤ 2^(C*2)) : Nat.card (ClassGroup (𝓞 k)) ≤ 2^500000 := by
  have hr : Real.sqrt |(discr k:ℝ)| ≤ (2:ℝ)^C := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← pow_mul,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hd
  have h := class_bound_of_reps (k := k) (2^C) (fun c => by
    obtain ⟨I,hI,hN⟩ := exists_ideal_in_class_of_norm_le c
    refine ⟨I,hI,?_⟩
    rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,hk] at hN
    norm_num [Nat.factorial] at hN
    have hpos : (0:ℝ) < 2^C := by positivity
    have ht : ((I.val.absNorm):ℝ) < (2:ℝ)^C := by linarith
    exact_mod_cast ht)
  rw [hk,← pow_mul] at h
  exact h

end Density.Tower
