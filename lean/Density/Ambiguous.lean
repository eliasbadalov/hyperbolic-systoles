import Density.Capitulate

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M]

namespace Quad
variable (q : Quad k M) [IsGalois k M]

structure Label (x : Cl M) where
  I : Id M
  rep : ClassGroup.mk0 I = x
  r : 𝓞 M
  s : 𝓞 M
  hr : r ≠ 0
  hs : s ≠ 0
  relation : Ideal.span {r} * I.val = Ideal.span {s} * (q.tau • I.val)
  u : (𝓞 k)ˣ
  norm : Algebra.intNorm (𝓞 k) (𝓞 M) r = u.val * Algebra.intNorm (𝓞 k) (𝓞 M) s

omit [IsGalois k M] in
theorem rel_twist (I : Ideal (𝓞 M)) :
    Ideal.relNorm (𝓞 k) (q.tau • I) = Ideal.relNorm (𝓞 k) I := by
  let _ : SMulCommClass (M ≃ₐ[k] M) (𝓞 k) (𝓞 M) := ⟨by
    intro g a x
    rw [Algebra.smul_def,Algebra.smul_def,smul_mul']
    exact congrArg (· * (g • x)) (Tower.act_fix g a)⟩
  exact Ideal.relNorm_smul (𝓞 k) q.tau I

omit [IsGalois k M] in
theorem has_label (x : q.diff.ker) : Nonempty (q.Label x.val) := by
  have hx : x.val = q.twist x.val := div_eq_one.mp x.prop
  obtain ⟨I,hi⟩ := ClassGroup.mk0_surjective x.val
  rw [← hi,q.twist_mk] at hx
  obtain ⟨r,s,hr,hs,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp hx
  change Ideal.span {r} * I.val = Ideal.span {s} * (q.tau • I.val) at he
  have hn := congrArg (Ideal.relNorm (𝓞 k)) he
  rw [map_mul,map_mul,q.rel_twist,Ideal.relNorm_singleton,Ideal.relNorm_singleton] at hn
  have hne : Ideal.relNorm (𝓞 k) I.val ≠ 0 := id_ne (rel k I)
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (mul_right_cancel₀ hne hn).symm
  exact ⟨⟨I,hi,r,s,hr,hs,he,u,hu.symm.trans (mul_comm _ _)⟩⟩

def label (x : q.diff.ker) := (q.has_label x).some

def code (x : q.diff.ker) : q.W := QuotientGroup.mk' q.data.n.range (q.label x).u

theorem code_eq {u v : (𝓞 k)ˣ}
    (h : QuotientGroup.mk' q.data.n.range u = QuotientGroup.mk' q.data.n.range v) :
    ∃ e : (𝓞 M)ˣ, Algebra.intNorm (𝓞 k) (𝓞 M) e.val = u.val * v.val := by
  have hv : v^2 ∈ q.data.n.range := ⟨q.data.j v,q.data.nj v⟩
  have hm : u*v ∈ q.data.n.range := by
    convert q.data.n.range.mul_mem (QuotientGroup.eq_iff_div_mem.mp h) hv using 1
    rw [pow_two,← mul_assoc,div_mul_cancel]
  obtain ⟨e,he⟩ := hm
  exact ⟨e,(unit_int e).trans (congrArg Units.val he)⟩

end Quad
end Density.Norms
