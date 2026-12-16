import Density.NormClasses

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M]

theorem int_field (x : 𝓞 M) :
    (↑(Algebra.intNorm (𝓞 k) (𝓞 M) x) : k) = Algebra.norm k (x:M) :=
  Algebra.algebraMap_intNorm (K := k) (L := M) x

theorem unit_int (x : (𝓞 M)ˣ) :
    Algebra.intNorm (𝓞 k) (𝓞 M) x.val = RingOfIntegers.norm k x.val :=
  RingOfIntegers.ext (int_field x.val)

namespace Quad
variable (q : Quad k M) [IsGalois k M]

theorem int_product (x : 𝓞 M) :
    algebraMap (𝓞 k) (𝓞 M) (Algebra.intNorm (𝓞 k) (𝓞 M) x) = x * act q.tau x := by
  apply RingOfIntegers.ext
  exact (congrArg (algebraMap k M) (int_field x)).trans (q.norm_formula (x:M))

omit [NumberField k] [IsGalois k M] in
theorem not_fixed : ∃ b : 𝓞 M, act q.tau b ≠ b := by
  by_contra! h
  apply q.nontrivial
  ext x
  obtain ⟨b,c,_,hc⟩ := IsFractionRing.div_surjective (𝓞 M) x
  have hf (a : 𝓞 M) : q.tau (a:M) = (a:M) := congrArg (fun y : 𝓞 M => (y:M)) (h a)
  change q.tau x = x
  rw [← hc,map_div₀]
  exact congrArg₂ (· / ·) (hf b) (hf c)

theorem act_int (x : 𝓞 M) : act q.tau (act q.tau x) = x :=
  RingOfIntegers.ext (q.act_twice x)

theorem integral_h90 {r s : 𝓞 M} (hr : r ≠ 0) (he : r * act q.tau r = s * act q.tau s) :
    ∃ c : 𝓞 M, c ≠ 0 ∧ r * act q.tau c = s * c := by
  have aux (x : 𝓞 M) : r * act q.tau (r * act q.tau x + act q.tau s * x) =
      s * (r * act q.tau x + act q.tau s * x) := by
    rw [map_add,map_mul,map_mul,q.act_int,q.act_int]
    linear_combination x * he
  by_cases h : r + act q.tau s = 0
  · obtain ⟨b,hb⟩ := q.not_fixed
    refine ⟨_,?_,aux b⟩
    rw [eq_neg_of_add_eq_zero_right h,neg_mul,← sub_eq_add_neg,← mul_sub]
    exact mul_ne_zero hr (sub_ne_zero.mpr hb)
  exact ⟨_,by simpa using h,aux 1⟩

end Quad
end Density.Norms
