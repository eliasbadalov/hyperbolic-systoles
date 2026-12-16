import Density.CodeSame
import Density.CapLower

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M]

namespace Quad
variable (q : Quad k M) [IsGalois k M]

theorem class_result [IsTotallyReal k] [IsTotallyReal M]
    (hu : differentIdeal (𝓞 k) (𝓞 M) = ⊤) (hn : (normCl k M).range.index ≤ 2) :
    Function.Surjective q.code ∧ (normCl k M).ker ≤ q.diff.range := by
  have := q.finiteW
  exact count_classes _ _ _ hn q.diff_le (q.cap_lower hu) q.code (q.code_same hu)

theorem norm_of_unit (hc : Function.Surjective q.code) (u : (𝓞 k)ˣ) :
    ∃ z : M, z ≠ 0 ∧ Algebra.norm k z = (u.val:k) := by
  obtain ⟨x,hx⟩ := hc (QuotientGroup.mk' q.data.n.range u)
  let a := q.label x
  have hm : u / a.u ∈ q.data.n.range := QuotientGroup.eq_iff_div_mem.mp hx.symm
  obtain ⟨e,he⟩ := hm
  have hu : (Algebra.intNorm (𝓞 k) (𝓞 M) e.val) * a.u.val = u.val := by
    rw [unit_int]
    exact congrArg Units.val ((eq_div_iff_mul_eq'.mp he))
  have hs := RingOfIntegers.coe_ne_zero_iff.mpr a.hs
  have hr := RingOfIntegers.coe_ne_zero_iff.mpr (mul_ne_zero e.ne_zero a.hr)
  refine ⟨(↑(e.val*a.r : 𝓞 M) : M) / (a.s:M),div_ne_zero hr hs,?_⟩
  apply mul_right_cancel₀ (show Algebra.norm k (a.s:M) ≠ 0 from Algebra.norm_ne_zero_iff.mpr hs)
  rw [← map_mul,div_mul_cancel₀ _ hs,← int_field,← int_field]
  have h : Algebra.intNorm (𝓞 k) (𝓞 M) (e.val * a.r) =
      u.val * Algebra.intNorm (𝓞 k) (𝓞 M) a.s := by
    rw [map_mul,a.norm,← mul_assoc,hu]
  rw [h]
  rfl

omit [IsGalois k M] in
theorem adjust_class {a : 𝓞 k} {I : Id M} (hi : Ideal.relNorm (𝓞 k) I.val = Ideal.span {a})
    (h : ClassGroup.mk0 I ∈ q.diff.range) :
    ∃ (r s : 𝓞 M) (u : (𝓞 k)ˣ), r ≠ 0 ∧ s ≠ 0 ∧
      Algebra.intNorm (𝓞 k) (𝓞 M) r * a = Algebra.intNorm (𝓞 k) (𝓞 M) s * u.val := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective y
  change ClassGroup.mk0 J / q.twist (ClassGroup.mk0 J) = ClassGroup.mk0 I at hy
  rw [q.twist_mk,div_eq_iff_eq_mul,← map_mul] at hy
  obtain ⟨r,s,hr,hs,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp hy.symm
  change Ideal.span {r} * (I.val * (q.tau • J.val)) = Ideal.span {s} * J.val at he
  have ht := congrArg (Ideal.relNorm (𝓞 k)) he
  rw [map_mul,map_mul,map_mul,q.rel_twist,hi,Ideal.relNorm_singleton,
    Ideal.relNorm_singleton,← mul_assoc,Ideal.span_singleton_mul_span_singleton] at ht
  have hn : Ideal.relNorm (𝓞 k) J.val ≠ 0 := id_ne (rel k J)
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (mul_right_cancel₀ hn ht).symm
  exact ⟨r,s,u,hr,hs,hu.symm⟩

set_option maxHeartbeats 600000 in
include q in
theorem prescribed [IsTotallyReal k] [IsTotallyReal M]
    (hu : differentIdeal (𝓞 k) (𝓞 M) = ⊤) (hn : (normCl k M).range.index ≤ 2)
    (a : 𝓞 k) (ha : a ≠ 0) (I : Ideal (𝓞 M)) (hi : Ideal.relNorm (𝓞 k) I = Ideal.span {a}) :
    ∃ z : M, z ≠ 0 ∧ Algebra.norm k z = (a:k) := by
  have hI : I ≠ 0 := fun h => ha (Ideal.span_singleton_eq_bot.mp
    (hi.symm.trans (Ideal.relNorm_eq_bot_iff.mpr h)))
  let J : Id M := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  have hj : ClassGroup.mk0 J ∈ (normCl k M).ker := by
    rw [MonoidHom.mem_ker,norm_mk,ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨a,hi⟩⟩
  obtain ⟨hc,hk⟩ := q.class_result hu hn
  obtain ⟨r,s,u,hr,hs,he⟩ := q.adjust_class (a := a) (I := J) hi (hk hj)
  obtain ⟨z,hz,h⟩ := q.norm_of_unit hc u
  have hr' := RingOfIntegers.coe_ne_zero_iff.mpr hr
  have hs' := RingOfIntegers.coe_ne_zero_iff.mpr hs
  refine ⟨(s:M)*z/(r:M),div_ne_zero (mul_ne_zero hs' hz) hr',?_⟩
  apply mul_right_cancel₀ (show Algebra.norm k (r:M) ≠ 0 from Algebra.norm_ne_zero_iff.mpr hr')
  rw [← map_mul,div_mul_cancel₀ _ hr',map_mul,h,← int_field,← int_field,mul_comm (a:k)]
  exact congrArg (fun x : 𝓞 k => (x:k)) he.symm

end Quad
end Density.Norms
