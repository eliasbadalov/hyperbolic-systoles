import Density.ClassBound
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

open NumberField Module Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

namespace EveryGenus37

/-- A dyadic partition counts pairs under a hyperbola without paying
a second copy of the discriminant exponent. -/
theorem hyperbola {ι : Type} {n C : ℕ} (hn : n = 2)
    (v : ι → Fin n → ℕ) (hi : Function.Injective v)
    (hp : ∀ c, 0 < ∏ i, v c i) (hu : ∀ c, (∏ i, v c i) < 2^C) :
    Nat.card ι ≤ C * 2^(C+1) := by
  subst n
  simp only [Fin.prod_univ_two] at hp hu
  let f (c : ι) := Nat.log 2 (v c 0)
  have hx (c) : 0 < v c 0 := (Nat.pos_of_mul_pos_right (hp c))
  have hy (c) : 0 < v c 1 := (Nat.pos_of_mul_pos_left (hp c))
  have hf (c) : f c < C := Nat.log_lt_of_lt_pow (hx c).ne'
    ((Nat.le_mul_of_pos_right _ (hy c)).trans_lt (hu c))
  have hx' (c) : v c 0 < 2^(f c+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hy' (c) : v c 1 < 2^(C-f c) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((2:ℕ)^(f c)))
    rw [← pow_add,Nat.add_sub_of_le (hf c).le]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (hx c).ne')).trans_lt (hu c)
  let code (c : ι) : Fin C × Fin (2^(C+1)) :=
    (⟨f c,hf c⟩,⟨v c 0 + 2^(f c+1) * v c 1,by
      calc
        _ < 2^(f c+1) * (v c 1 + 1) := by rw [mul_add,mul_one]; have := hx' c; omega
        _ ≤ 2^(f c+1) * 2^(C-f c) := Nat.mul_le_mul_left _ (hy' c)
        _ = _ := by rw [← pow_add,show f c + 1 + (C-f c) = C+1 by have := hf c; omega]⟩)
  have hinj : Function.Injective code := by
    intro c d h
    have he : f c = f d := congrArg (fun z => z.1.val) h
    have he' : v c 0 + 2^(f c+1) * v c 1 = v d 0 + 2^(f d+1) * v d 1 :=
      congrArg (fun z => z.2.val) h
    rw [he] at he'
    have hc := hx' c
    rw [he] at hc
    have h0 := congrArg (· % 2^(f d+1)) he'
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt (hx' d)] at h0
    rw [h0] at he'
    have h1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(f d+1)) (Nat.add_left_cancel he')
    apply hi
    funext j
    fin_cases j
    · exact h0
    · exact h1
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective code hinj

open Density Density.Zeta

variable {k : Type} [Field k] [NumberField k]

theorem class_count (C : ℕ) (hk : finrank ℚ k = 2)
    (h : ∀ c : ClassGroup (𝓞 k), ∃ I : (Ideal (𝓞 k))⁰, ClassGroup.mk0 I = c ∧
      (I : Ideal (𝓞 k)).absNorm < 2^C) :
    Nat.card (ClassGroup (𝓞 k)) ≤ C * 2^(C+1) := by
  classical
  choose I hI hN using h
  let v := fun c => coords (normalizedFactors (I c).val)
  have hn (c) : (I c).val ≠ 0 := nonZeroDivisors.ne_zero (I c).prop
  have hv (c) : ∏ i, v c i = (I c).val.absNorm := by
    unfold v
    rw [coords_prod,Ideal.prod_normalizedFactors_eq_self (hn c)]
  apply hyperbola hk v
  · intro c d he
    have hprod := congrArg Multiset.prod (coords_inj (max_factors _) (max_factors _) he)
    rw [Ideal.prod_normalizedFactors_eq_self (hn c),Ideal.prod_normalizedFactors_eq_self (hn d)] at hprod
    rw [← hI c,← hI d,show I c = I d from Subtype.ext hprod]
  · intro c
    rw [hv]
    exact Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors (I c))
  · intro c
    rw [hv]
    exact hN c

set_option exponentiation.threshold 50000 in
theorem quadratic_class [IsTotallyReal k] (hk : finrank ℚ k = 2)
    {C : ℕ} (hC : C ≤ 22366) (hd : (discr k).natAbs ≤ 2^(C*2)) :
    Nat.card (ClassGroup (𝓞 k)) ≤ 2^22382 := by
  have hr : Real.sqrt |(discr k:ℝ)| ≤ (2:ℝ)^C := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← pow_mul,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hd
  have h := class_count C hk (fun c => by
    obtain ⟨I,hI,hN⟩ := exists_ideal_in_class_of_norm_le c
    refine ⟨I,hI,?_⟩
    rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,hk] at hN
    norm_num [Nat.factorial] at hN
    have hpos : (0:ℝ) < 2^C := by positivity
    have ht : ((I.val.absNorm):ℝ) < (2:ℝ)^C := by linarith
    exact_mod_cast ht)
  calc
    _ ≤ C * 2^(C+1) := h
    _ ≤ 2^15 * 2^(C+1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end EveryGenus37
