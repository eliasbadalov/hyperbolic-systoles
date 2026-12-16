import Density.LocalClasses
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

open NumberField UniqueFactorizationMonoid
open scoped NumberField Pointwise
namespace Density.Tower

theorem cancel_sq {R : Type} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    {a b c : R} (ha : a ≠ 0) (he : a^2 * b = c^2) : IsSquare b := by
  obtain ⟨d,hd⟩ := (pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (show a^2 ∣ c^2 from ⟨b,he.symm⟩)
  rw [hd,mul_pow,mul_right_inj' (pow_ne_zero 2 ha)] at he
  exact ⟨d,he.trans (pow_two _)⟩

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem smul_sqfree {R G : Type} [CommMonoid R] [Group G] [MulDistribMulAction G R]
    {d : R} (hd : Squarefree d) (g : G) : Squarefree (g • d) := by
  rintro x ⟨y,hy⟩
  have h := congrArg (g⁻¹ • ·) hy
  rw [inv_smul_smul,smul_mul',smul_mul'] at h
  have hu := (hd (g⁻¹ • x) ⟨_,h⟩).map (MulDistribMulAction.toMonoidHom R g)
  change IsUnit (g • g⁻¹ • x) at hu
  rwa [smul_inv_smul] at hu

variable [NumberField L]

theorem invariant_support {a : 𝓞 L} (hn : a ≠ 0) (hs : Stable k (a:L))
    {D J : Ideal (𝓞 L)} (hD : Squarefree D) (hJ : J^2 * D = Ideal.span {a}) :
    ∀ g : L ≃ₐ[k] L, g • D = D := by
  intro g
  have he : (g • J)^2 * (g • D) = Ideal.span {act g a} := by
    rw [← smul_pow',← smul_mul',hJ,Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]
    rfl
  have hj : J ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide),zero_mul] at hJ
    exact hn (Ideal.span_singleton_eq_bot.mp hJ.symm)
  have hg : g • J ≠ 0 := by
    intro hz
    have hx := congrArg (g⁻¹ • ·) hz
    rw [inv_smul_smul,smul_zero] at hx
    exact hj hx
  obtain ⟨c,hc⟩ := hs.int_root g
  apply associated_iff_eq.mp
  apply (smul_sqfree hD g).associated_of_isSquare_mul hD
  apply cancel_sq (mul_ne_zero hg hj) (c := Ideal.span {c})
  rw [mul_pow,mul_mul_mul_comm,he,hJ,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_pow,hc]

end Density.Tower
