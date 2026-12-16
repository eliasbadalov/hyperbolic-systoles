import Density.Slack
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open NumberField Module QuadraticAlgebra
open scoped NumberField QuadraticAlgebra ComplexConjugate
namespace Density.Tower

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def Stable (k : Type) [Field k] [Algebra k L] (a : L) : Prop :=
  ∀ g : L ≃ₐ[k] L, ∃ b : L, g a = a * b^2

def AllPositive (a : L) : Prop :=
  ∀ φ : L →+* ℂ, ∃ x : ℝ, φ a = (x:ℂ)^2

theorem radical_stable [NumberField k] [NumberField L] [IsGalois k L] {a : L}
    [Fact (¬ IsSquare a)] (ha : Stable k a) :
    IsGalois k (QuadraticAlgebra L a 0) := by
  let M := QuadraticAlgebra L a 0
  let : NumberField M := NumberField.of_module_finite L M
  let Ω := AlgebraicClosure k
  let j : M →ₐ[k] Ω := IsAlgClosed.lift
  let f := j.comp (IsScalarTower.toAlgHom k L M)
  let : Algebra L Ω := f.toRingHom.toAlgebra
  let : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hnormal : Normal k j.fieldRange := by
    apply IntermediateField.normal_iff_forall_map_le.mpr
    rintro σ _ ⟨_,⟨z,rfl⟩,rfl⟩
    let g := σ.restrictNormal' L
    have he (x : L) : σ (j (algebraMap L M x)) = j (algebraMap L M (g x)) :=
      (σ.restrictNormal_commutes L x).symm
    have hinc (x : L) : σ (j (algebraMap L M x)) ∈ j.fieldRange :=
      ⟨_,(he x).symm⟩
    have hw : (ω:M)^2 = algebraMap L M a := by
      rw [pow_two,omega_mul_omega_eq_algebraMap]; simp; rfl
    obtain ⟨b,hb⟩ := ha g
    have hs : σ (j (ω:M)) ^ 2 = j ((ω:M) * algebraMap L M b) ^ 2 := by
      rw [← map_pow,← map_pow,hw,he,hb,← map_pow,mul_pow,hw,map_mul,map_pow]
    have hom : σ (j (ω:M)) ∈ j.fieldRange := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
      · exact ⟨_,h.symm⟩
      · rw [h]; exact neg_mem (show j _ ∈ j.fieldRange from ⟨_,rfl⟩)
    rw [← re_smul_add_im_smul z,Algebra.smul_def,Algebra.smul_def,mul_one,map_add,
      map_mul,map_add,map_mul]
    exact add_mem (hinc _) (mul_mem (hinc _) hom)
  have : Normal k M := Normal.of_algEquiv j.equivFieldRange.symm
  exact {}

theorem radical_positive [NumberField L] [IsTotallyReal L] {a : L}
    [Fact (¬ IsSquare a)] (ha : AllPositive a) :
    IsTotallyReal (QuadraticAlgebra L a 0) := by
  let M := QuadraticAlgebra L a 0
  constructor
  intro w
  rw [InfinitePlace.isReal_iff,ComplexEmbedding.isReal_iff]
  let φ := w.embedding
  let ψ := φ.comp (algebraMap L M)
  have he : (ω:M)^2 = algebraMap L M a := by
    rw [pow_two,omega_mul_omega_eq_algebraMap]; simp; rfl
  obtain ⟨x,hx⟩ := ha ψ
  have hs : (φ (ω:M))^2 = (x:ℂ)^2 := by rw [← map_pow,he]; exact hx
  have hfix : conj (φ (ω:M)) = φ (ω:M) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h <;> rw [h] <;> simp
  have hr (z : L) : conj (φ (algebraMap L M z)) = φ (algebraMap L M z) :=
    DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal ψ)) z
  change ComplexEmbedding.conjugate φ = φ
  ext z
  rw [ComplexEmbedding.conjugate_coe_eq, ← re_smul_add_im_smul z,
    Algebra.smul_def,Algebra.smul_def]
  simp only [map_add,map_mul,map_one,hfix]
  rw [hr,hr]

end Density.Tower
