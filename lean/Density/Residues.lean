import Density.BinaryNorm
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

open NumberField
open scoped NumberField
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] {N : 𝓞 E}

def divisors (N : 𝓞 E) := {P : Ideal (𝓞 E) // P.IsMaximal ∧ N ∈ P}

theorem finite_divisors (hN : N ≠ 0) : Finite (divisors N) := by
  let I := Ideal.span {N}
  have hi : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hN
  have hf : {P : Ideal (𝓞 E) | P.IsMaximal ∧ N ∈ P}.Finite := by
    refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 E) I.absNorm).subset ?_
    intro P hP
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi))
      (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hP.2))
  exact hf.to_subtype

theorem patch (hN : N ≠ 0) (t : ∀ P : divisors N, 𝓞 E ⧸ P.val) :
    ∃ y : 𝓞 E, ∀ P : divisors N, Ideal.Quotient.mk P.val y = t P := by
  have := finite_divisors hN
  apply Ideal.pi_quotient_surjective (I := fun P : divisors N => P.val) _ t
  intro P Q hn
  have : P.val.IsMaximal := P.property.1
  have : Q.val.IsMaximal := Q.property.1
  exact Ideal.isCoprime_of_isMaximal fun e => hn (Subtype.ext e)

omit [NumberField E] in
theorem maximal_test {x : 𝓞 E} (h : ∀ P : divisors N, x ∉ P.val) : IsCoprime x N := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra he
  obtain ⟨P,hP,ht⟩ := Ideal.exists_le_maximal _ he
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem] at ht
  exact h ⟨P,hP,ht.2⟩ ht.1

theorem avoid (hN : N ≠ 0) {x y : 𝓞 E} (h : IsCoprime x y) :
    ∃ z : 𝓞 E, y ∣ z-x ∧ IsCoprime z N := by
  classical
  obtain ⟨t,ht⟩ := patch hN (fun P => if x ∈ P.val then 1 else 0)
  refine ⟨x+y*t,by rw [add_sub_cancel_left]; exact dvd_mul_right _ _, maximal_test ?_⟩
  intro P
  have : P.val.IsMaximal := P.property.1
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul,ht]
  split
  · rename_i hx
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_add, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem h hx
  · rwa [mul_zero,add_zero,Ideal.Quotient.eq_zero_iff_mem]

theorem radical_test (hN : N ≠ 0) {x : 𝓞 E} (h : ∀ P : divisors N, x ∈ P.val) :
    x ∈ (Ideal.span {N}).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  intro P hP
  have hm := (Ideal.span_singleton_le_iff_mem P).mp hP.1
  have hn : P ≠ ⊥ := by
    intro e
    rw [e,Ideal.mem_bot] at hm
    exact hN hm
  exact h ⟨P,hP.2.isMaximal_of_ne_bot hn,hm⟩

end Density.Quat
