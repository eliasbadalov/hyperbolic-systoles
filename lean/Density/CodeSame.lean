import Density.Ambiguous

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M]

namespace Quad
variable (q : Quad k M) [IsGalois k M]

theorem extended_of_norm_equal (hu : differentIdeal (𝓞 k) (𝓞 M) = ⊤)
    (I : Id M) {r s : 𝓞 M} (hr : r ≠ 0)
    (he : Ideal.span {r} * I.val = Ideal.span {s} * (q.tau • I.val))
    (hn : Algebra.intNorm (𝓞 k) (𝓞 M) r = Algebra.intNorm (𝓞 k) (𝓞 M) s) :
    ClassGroup.mk0 I ∈ (extend k M).range := by
  have ht := congrArg (algebraMap (𝓞 k) (𝓞 M)) hn
  rw [q.int_product,q.int_product] at ht
  obtain ⟨c,hc,h⟩ := q.integral_h90 hr ht
  have hf : q.tau • (Ideal.span {c} * I.val) = Ideal.span {c} * I.val := by
    apply mul_left_cancel₀ (show Ideal.span {r} ≠ 0 from mt Ideal.span_singleton_eq_bot.mp hr)
    rw [smul_mul',q.span_act,← mul_assoc,Ideal.span_singleton_mul_span_singleton,h,
      mul_comm s,← Ideal.span_singleton_mul_span_singleton,mul_assoc,← he]
    ac_rfl
  obtain ⟨J,hj⟩ := q.descId hu (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp hc) (id_ne I)) hf
  refine ⟨ClassGroup.mk0 J,?_⟩
  rw [extend_mk]
  exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨1,c,one_ne_zero,hc,
    by rw [hj,Ideal.span_singleton_one,← Ideal.one_eq_top,one_mul]⟩

theorem code_same (hu : differentIdeal (𝓞 k) (𝓞 M) = ⊤)
    (x y : q.diff.ker) (he : q.code x = q.code y) :
    x.val * y.val ∈ (extend k M).range := by
  let a := q.label x
  let b := q.label y
  obtain ⟨e,he⟩ := q.code_eq (u := a.u) (v := b.u) he
  rw [← a.rep,← b.rep,← map_mul]
  apply q.extended_of_norm_equal hu _ (s := e.val * (a.s*b.s)) (mul_ne_zero a.hr b.hr)
  · change Ideal.span {a.r * b.r} * (a.I.val * b.I.val) = _ * (q.tau • (a.I.val * b.I.val))
    rw [← Ideal.span_singleton_mul_span_singleton,mul_mul_mul_comm,a.relation,b.relation,
      ← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr e.isUnit,
      ← Ideal.one_eq_top,one_mul,← Ideal.span_singleton_mul_span_singleton,smul_mul']
    ac_rfl
  rw [map_mul,map_mul,map_mul,he,a.norm,b.norm]
  ac_rfl

end Quad
end Density.Norms
