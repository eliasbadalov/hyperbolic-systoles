import Density.DescIdeals
import Density.IntegralH90

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M]

namespace Quad
variable (q : Quad k M) [IsGalois k M]

abbrev T := q.data.n.ker ⧸ q.data.delta.range
abbrev W := (𝓞 k)ˣ ⧸ q.data.n.range

theorem unit_h90 (v : q.data.n.ker) :
    ∃ c : 𝓞 M, c ≠ 0 ∧ act q.tau c = v.val.val * c := by
  have h := q.data.norm v.val
  rw [show q.data.n v.val = 1 from v.prop,map_one] at h
  have hn : (1 : 𝓞 M) * act q.tau 1 = v.val.val * act q.tau v.val.val := by
    rw [map_one,one_mul]
    exact congrArg Units.val h
  simpa only [one_mul] using q.integral_h90 one_ne_zero hn

omit [NumberField k] [NumberField M] [IsGalois k M] in
theorem span_act (c : 𝓞 M) : q.tau • Ideal.span {c} = Ideal.span {act q.tau c} := by
  rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]
  rfl

theorem cap_witness (hu : differentIdeal (𝓞 k) (𝓞 M) = ⊤) (x : q.T) :
    ∃ (I : Id k) (c : 𝓞 M) (v : q.data.n.ker),
      (extId M I).val = Ideal.span {c} ∧ c ≠ 0 ∧ act q.tau c = v.val.val * c ∧
      QuotientGroup.mk' q.data.delta.range v = x := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective q.data.delta.range x
  obtain ⟨c,hc,he⟩ := q.unit_h90 v
  have hf : q.tau • Ideal.span {c} = Ideal.span {c} := by
    rw [q.span_act,he,← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr v.val.isUnit,← Ideal.one_eq_top,one_mul]
  obtain ⟨I,hi⟩ := q.descId hu (mt Ideal.span_singleton_eq_bot.mp hc) hf
  exact ⟨I,c,v,hi,hc,he,rfl⟩

theorem unit_quot {v w : q.data.n.ker} {A B : 𝓞 M} (ha : A ≠ 0)
    (hv : act q.tau A = v.val.val * A) (hw : act q.tau B = w.val.val * B)
    (he : Ideal.span {A} = Ideal.span {B}) :
    QuotientGroup.mk' q.data.delta.range v = QuotientGroup.mk' q.data.delta.range w := by
  obtain ⟨e,he⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  have ht := congrArg (act q.tau) he
  rw [map_mul,hv,hw,← he] at ht
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨e,Subtype.ext ?_⟩
  change e / q.data.s e = v.val / w.val
  apply div_eq_div_iff_mul_eq_mul.mpr
  apply Units.ext
  change e.val * w.val.val = v.val.val * act q.tau e.val
  apply mul_right_cancel₀ ha
  calc
    _ = w.val.val * (A * e.val) := by ac_rfl
    _ = v.val.val * A * act q.tau e.val := ht.symm
    _ = _ := by ac_rfl

theorem cap_same {v w : q.data.n.ker} {I J : Id k} {c d : 𝓞 M}
    (hi : (extId M I).val = Ideal.span {c}) (hj : (extId M J).val = Ideal.span {d})
    (hc : c ≠ 0) (hv : act q.tau c = v.val.val * c) (hw : act q.tau d = w.val.val * d)
    (he : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    QuotientGroup.mk' q.data.delta.range v = QuotientGroup.mk' q.data.delta.range w := by
  obtain ⟨a,b,ha,_,hab⟩ := ClassGroup.mk0_eq_mk0_iff.mp he
  let f := algebraMap (𝓞 k) (𝓞 M)
  have ht := congrArg (Ideal.map f) hab
  rw [Ideal.map_mul,Ideal.map_mul,Ideal.map_span,Ideal.map_span,Set.image_singleton,
    Set.image_singleton,show I.val.map f = _ from hi,show J.val.map f = _ from hj,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton] at ht
  have hn : f a ≠ 0 := fun h => ha (FaithfulSMul.algebraMap_injective _ (𝓞 M)
    (h.trans (map_zero f).symm))
  apply q.unit_quot (mul_ne_zero hn hc) _ _ ht
  · rw [map_mul,Tower.act_fix q.tau,hv]; ac_rfl
  rw [map_mul,Tower.act_fix q.tau,hw]; ac_rfl

end Quad
end Density.Norms
