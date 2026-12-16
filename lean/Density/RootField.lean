import Density.Quadratic
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension

open NumberField Module QuadraticAlgebra
open scoped NumberField QuadraticAlgebra ComplexConjugate
namespace Density.Tower

variable {L : Type} [Field L] [NumberField L] {a : ℕ}

omit [NumberField L] in
theorem radical_galois (k : Type) [Field k] [NumberField k] [Algebra k L] [IsGalois k L]
    [h : Fact (¬ IsSquare (a:L))] :
    IsGalois k (QuadraticAlgebra L (a:L) 0) := by
  let M := QuadraticAlgebra L (a:L) 0
  have hns : ¬ IsSquare (a:k) := by
    rintro ⟨x,hx⟩
    exact h.out ⟨algebraMap k L x,by rw [← map_mul,← hx,map_natCast]⟩
  let : Fact (¬ IsSquare (a:k)) := ⟨hns⟩
  let D := QuadraticAlgebra k (a:k) 0
  let f : L →ₐ[k] M := IsScalarTower.toAlgHom k L M
  let g : D →ₐ[k] M := QuadraticAlgebra.lift ⟨(ω:M),by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [Algebra.smul_def]⟩
  have hω : g (ω:D) = (ω:M) := by
    change (ω:D).re • (1:M) + (ω:D).im • (ω:M) = _
    simp
  have he : f.fieldRange ⊔ g.fieldRange = ⊤ := by
    refine top_unique fun z _ => ?_
    have hf (y : L) : algebraMap L M y ∈ f.fieldRange ⊔ g.fieldRange :=
      (show f.fieldRange ≤ f.fieldRange ⊔ g.fieldRange from le_sup_left)
        (show f y ∈ f.fieldRange from ⟨_,rfl⟩)
    have hg : (ω:M) ∈ f.fieldRange ⊔ g.fieldRange :=
      (show g.fieldRange ≤ f.fieldRange ⊔ g.fieldRange from le_sup_right)
        (show (ω:M) ∈ g.fieldRange from ⟨_,hω⟩)
    rw [← QuadraticAlgebra.re_smul_add_im_smul z,Algebra.smul_def,Algebra.smul_def,mul_one]
    exact add_mem (hf _) (mul_mem (hf _) hg)
  have : Normal k f.fieldRange := Normal.of_algEquiv f.equivFieldRange
  have : Normal k g.fieldRange := Normal.of_algEquiv g.equivFieldRange
  have ht : Normal k (⊤ : IntermediateField k M) := he ▸
    (inferInstance : Normal k (f.fieldRange ⊔ g.fieldRange : IntermediateField k M))
  have : Normal k M := Normal.of_algEquiv (IntermediateField.topEquiv : _ ≃ₐ[k] M)
  exact {}

theorem radical_real [IsTotallyReal L] [Fact (¬ IsSquare (a:L))] :
    IsTotallyReal (QuadraticAlgebra L (a:L) 0) := by
  let M := QuadraticAlgebra L (a:L) 0
  constructor
  intro w
  rw [InfinitePlace.isReal_iff,ComplexEmbedding.isReal_iff]
  let φ := w.embedding
  have he : (ω:M)^2 = (a:M) := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have hs : (φ ω)^2 = (↑(Real.sqrt a):ℂ)^2 := by
    rw [← map_pow,he,map_natCast,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
  have hfix : conj (φ ω) = φ ω := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h <;> rw [h] <;> simp
  have hr (z : L) : conj (φ (algebraMap L M z)) = φ (algebraMap L M z) := by
    let ψ := φ.comp (algebraMap L M)
    exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal ψ)) z
  change ComplexEmbedding.conjugate φ = φ
  ext z
  rw [ComplexEmbedding.conjugate_coe_eq,← QuadraticAlgebra.re_smul_add_im_smul z,
    Algebra.smul_def,Algebra.smul_def]
  simp only [map_add,map_mul,map_one,hfix]
  rw [hr,hr]

theorem integral_half {M : Type} [Field M] [CharZero M]
    (δ : M) (hδ : δ^2 = (a:M)) (ha : a % 4 = 1) :
    IsIntegral ℤ ((1+δ)/2) := by
  let b := a/4
  have hb : a = 4*b + 1 := by unfold b; omega
  have hf : (a:M) = 4*(b:M)+1 := by exact_mod_cast hb
  let y := (1+δ)/2
  have hy : y^2 - y - (b:M) = 0 := by
    unfold y
    linear_combination hδ / 4 + hf / 4
  refine ⟨Polynomial.X^2 - Polynomial.X - Polynomial.C (b:ℤ),?_,?_⟩
  · apply Polynomial.Monic.sub_of_left
    · exact (Polynomial.monic_X_pow _).sub_of_left (by simp)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt (by simp)]
        simp)
  · simpa [y] using hy

end Density.Tower
