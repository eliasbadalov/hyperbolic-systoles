import Density.Quaternion
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section
open Matrix
open scoped MatrixGroups
namespace Density.Quat
variable {R : Type} [CommRing R] {a b u v : R}

/-- A solution of the binary norm equation yields an explicit matrix map.
This works even over commutative rings with zero divisors. -/
def matrixBasis (h : u^2 - a*v^2 = b) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) R) a 0 b where
  i := !![0,a;1,0]
  j := !![u,-a*v;v,-u]
  k := !![a*v,-a*u;u,-a*v]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← h] <;> ring
  i_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def mat (h : u^2 - a*v^2 = b) := (matrixBasis h).liftHom

theorem mat_trace (h : u^2 - a*v^2 = b) (x : Q a b) :
    Matrix.trace (mat h x) = 2*x.re := by
  change Matrix.trace ((matrixBasis h).lift x) = _
  simp [Matrix.trace_fin_two, QuaternionAlgebra.Basis.lift, matrixBasis,
    Algebra.algebraMap_eq_smul_one]
  ring

theorem mat_det (h : u^2 - a*v^2 = b) (x : Q a b) : (mat h x).det = nrd x := by
  change ((matrixBasis h).lift x).det = _
  simp [Matrix.det_fin_two, QuaternionAlgebra.Basis.lift, matrixBasis,
    Algebra.algebraMap_eq_smul_one, nrd_eq]
  linear_combination (a * x.imK^2 - x.imJ^2) * h

variable {G : Type} [Group G]

def normOneMap (f : G →* Q a b) (hf : ∀ g, nrd (f g) = 1)
    (h : u^2 - a*v^2 = b) : G →* SL(2,R) where
  toFun g := ⟨mat h (f g), (mat_det h _).trans (hf g)⟩
  map_one' := by apply Subtype.ext; exact (congrArg (mat h) f.map_one).trans (map_one _)
  map_mul' x y := by
    apply Subtype.ext
    exact (congrArg (mat h) (f.map_mul x y)).trans (map_mul _ _ _)

end Density.Quat
