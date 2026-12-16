import Density.InertEven

open NumberField Module IntermediateField
open scoped NumberField
namespace Density.Tower

/-- Principal norms of ideals in unramified totally real quadratic
extensions are norms of elements, with the prescribed generator. -/
def NormPrinciple : Prop :=
  ∀ (k M : Type) [Field k] [Field M] [NumberField k] [NumberField M] [Algebra k M]
    [IsTotallyReal k] [IsTotallyReal M] [IsGalois k M],
    finrank k M = 2 → differentIdeal (𝓞 k) (𝓞 M) = ⊤ →
    ∀ a : 𝓞 k, a ≠ 0 → (∃ I : Ideal (𝓞 M), Ideal.relNorm (𝓞 k) I = Ideal.span {a}) →
      ∃ z : M, z ≠ 0 ∧ ∀ τ : M ≃ₐ[k] M, τ ≠ 1 → τ z * z = algebraMap k M (a:k)

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    [IsGalois k L]

theorem fixed_integral {x : Lˣ} (hx : ∀ g : L ≃ₐ[k] L, g • x = x) :
    ∃ (a : 𝓞 k) (y : Lˣ), a ≠ 0 ∧ (∀ g : L ≃ₐ[k] L, g • y = y) ∧
      (↑(x*y^2) : L) = algebraMap k L (a:k) := by
  have h : (x:L) ∈ Set.range (algebraMap k L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun g => congrArg Units.val (hx g)
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,c,hc,hbc⟩ := IsFractionRing.div_surjective (𝓞 k) u
  have hc' : (c:k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  have hb : (b:k) = u*(c:k) := (div_eq_iff hc').mp hbc
  let y := Units.mk0 (algebraMap k L (c:k)) ((map_ne_zero _).mpr hc')
  have he : (↑(x*y^2) : L) = algebraMap k L (↑(b*c : 𝓞 k):k) := by
    change (x:L)*algebraMap k L (c:k)^2 = algebraMap k L ((b:k)*(c:k))
    rw [hb,map_mul,map_mul,hu,pow_two,mul_assoc]
  refine ⟨b*c,y,?_,fun g => Units.ext (g.commutes (c:k)),he⟩
  intro hz
  exact (x*y^2).ne_zero (he.trans (by rw [hz]; simp))

theorem quadratic_norms_of_principle (hp : NormPrinciple) : QuadraticNorms := by
  intro k L kf lf kn ln la kt lt lg _ _ hu H hi x hx he
  let M := fixedField H
  have hH : H.Normal := Subgroup.normal_of_index_eq_two hi
  have hr : IsTotallyReal M := IsTotallyReal.of_algebra M L
  obtain ⟨a,y,han,hy,ha⟩ := fixed_integral hx
  have hv := even_ideal hu hi he y a ha
  obtain ⟨z,hz,hn⟩ := hp k M (fixed_degree hi) (different_below M hu) a han hv
  let b := Units.mk0 (algebraMap M L z) ((map_ne_zero _).mpr hz)
  refine ⟨b/y,?_,?_⟩
  · intro g hg
    rw [smul_div',hy]
    congr 1
    apply Units.ext
    exact (mem_fixingSubgroup_iff (fixedField H) g).mp
      ((fixingSubgroup_fixedField H).symm ▸ hg) z.val z.prop
  intro g hg
  have hne : g.restrictNormal M ≠ 1 := by
    intro hh
    apply hg
    rw [← fixingSubgroup_fixedField H,← IntermediateField.restrictNormalHom_ker]
    exact hh
  have hh : g • b * b = x*y^2 := by
    apply Units.ext
    rw [ha]
    change g (algebraMap M L z) * algebraMap M L z = _
    rw [← g.restrictNormal_commutes M,← map_mul,hn _ hne,← IsScalarTower.algebraMap_apply]
  rw [smul_div',hy,div_mul_div_comm,hh,← pow_two,mul_div_cancel_right]

end Density.Tower
