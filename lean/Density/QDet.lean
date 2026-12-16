import Density.QClasses
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

open NumberField Module Matrix QuaternionAlgebra
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

variable {R : Type} [CommRing R] {a b : R}

theorem det_left (x : Q a b) :
    LinearMap.det (LinearMap.mulLeft R x) = nrd x ^ 2 := by
  let e := basisOneIJK a 0 b
  let f : Fin 4 → Q a b :=
    ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
  have he (i : Fin 4) : e i = f i := by
    apply e.repr.injective
    ext j
    rw [Module.Basis.repr_self,Finsupp.single_apply]
    change _ = (basisOneIJK a 0 b).repr (f i) j
    rw [coe_basisOneIJK_repr]
    fin_cases i <;> fin_cases j <;> simp [f]
  have hm : LinearMap.toMatrix e e (LinearMap.mulLeft R x) =
      !![x.re, a*x.imI, b*x.imJ, -a*b*x.imK;
         x.imI,x.re,b*x.imK,-b*x.imJ;
         x.imJ,-a*x.imK,x.re,a*x.imI;
         x.imK,-x.imJ,x.imI,x.re] := by
    ext i j
    rw [LinearMap.toMatrix_apply,he]
    change (basisOneIJK a 0 b).repr (x*f j) i = _
    rw [coe_basisOneIJK_repr]
    fin_cases i <;> fin_cases j <;> simp [f]
  rw [← LinearMap.det_toMatrix e,hm,Matrix.det_succ_row_zero,nrd_eq]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Fin.succAbove]
  ring

variable {E : Type} [Field E] [NumberField E] {c : 𝓞 E}

def leftZ (x : Order c) := (LinearMap.mulLeft (𝓞 E) x).restrictScalars ℤ

omit [NumberField E] in
theorem left_inj {x : Order c} (hx : nrd x ≠ 0) : Function.Injective (leftZ x) := by
  intro y z h
  change x*y = x*z at h
  have h' := congrArg (fun t => star x*t) h
  rw [← mul_assoc,← mul_assoc,conj_mul,← Algebra.smul_def,← Algebra.smul_def] at h'
  exact smul_right_injective (Order c) hx h'

theorem quotient_card {x : Order c} (hx : nrd x ≠ 0) :
    Nat.card (Order c ⧸ LinearMap.range (leftZ x)) =
      (Ideal.span {nrd x}).absNorm ^ 2 := by
  let : Module.Free ℤ (Order c) := Module.Free.of_basis
    ((RingOfIntegers.basis E).smulTower (basisOneIJK (-1) 0 c))
  let : Module.Finite ℤ (Order c) := Module.Finite.trans (𝓞 E) (Order c)
  have he := Submodule.natAbs_det_equiv (LinearMap.range (leftZ x))
    (LinearEquiv.ofInjective (leftZ x) (left_inj hx))
  change (leftZ x).det.natAbs = _ at he
  rw [← he,leftZ,LinearMap.det_restrictScalars,det_left,map_pow,Int.natAbs_pow,
    Ideal.absNorm_span_singleton]

end Density.Quat
