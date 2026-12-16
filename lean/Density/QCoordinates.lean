import Density.QFrames

open NumberField Module Matrix Finset
open scoped NumberField Classical MatrixGroups
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {σ : Places E} {b : 𝓞 E}

abbrev Order (b : 𝓞 E) := Q (-1) b

def element (b : 𝓞 E) (z : Axis E → ℤ) : Order b :=
  ⟨coordinate z 0,coordinate z 1,coordinate z 2,coordinate z 3⟩

omit [IsTotallyReal E] in
theorem element_inj (b : 𝓞 E) : Function.Injective (element b) := by
  intro x y he
  have h (i : Fin 4) : coordinate x i = coordinate y i := by
    fin_cases i
    · exact congrArg QuaternionAlgebra.re he
    · exact congrArg QuaternionAlgebra.imI he
    · exact congrArg QuaternionAlgebra.imJ he
    · exact congrArg QuaternionAlgebra.imK he
  funext ⟨i,τ⟩
  have hx : ∑ j, (x (i,j)-y (i,j)) • integralBasis E j = 0 := by
    simp only [sub_smul,sum_sub_distrib]
    exact sub_eq_zero.mpr (h i)
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (integralBasis E).linearIndependent
    (fun j => x (i,j)-y (i,j)) hx τ)

def Signature.matrix (s : Signature σ (-1) b) : Order b →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (mat s.eqn).toRingHom.comp (changeRing (evalInt σ) (-1) b)

omit [NumberField E] in
theorem Signature.det_matrix (s : Signature σ (-1) b) (x : Order b) :
    (s.matrix x).det = evalInt σ (nrd x) :=
  (mat_det s.eqn _).trans (nrd_change _ _)

def flatten (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ := ![M 0 0,M 0 1,M 1 0,M 1 1]

theorem right_mul_flatten (g : SL(2,ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rightFrame g *ᵥ flatten M = flatten (M*g.val) := by
  ext i
  fin_cases i <;>
    simp [rightFrame,flatten,Matrix.mulVec,dotProduct,Fin.sum_univ_succ, Matrix.mul_apply,mul_comm]

theorem frame_apply (g : SL(2,ℝ)) (z : Axis E → ℤ) (i : Fin 4) (τ : Places E) :
    (frameMat σ b g *ᵥ (fun j => (z j:ℝ))) (i,τ) =
      (frame σ b g τ *ᵥ (fun j => evalInt τ (coordinate z j))) i := by
  rw [frameMat, ← Matrix.mulVec_mulVec, blocks_apply]
  simp_rw [four_apply]

theorem frame_split (s : Signature σ (-1) b) (g : SL(2,ℝ)) (z : Axis E → ℤ) (i : Fin 4) :
    (frameMat σ b g *ᵥ (fun j => (z j:ℝ))) (i,σ) =
      flatten (s.matrix (element b z) * g.val) i := by
  rw [frame_apply, frame,ite_eq_left rfl, ← Matrix.mulVec_mulVec, ← right_mul_flatten]
  suffices splitFrame (Real.sqrt (evalInt σ b)) *ᵥ (fun j => evalInt σ (coordinate z j)) =
      flatten (s.matrix (element b z)) by rw [this]
  change _ = flatten ((matrixBasis s.eqn).lift (changeRing _ _ _ _))
  ext j
  fin_cases j <;> simp [splitFrame,Matrix.mulVec,dotProduct, Fin.sum_univ_succ, flatten,
    QuaternionAlgebra.Basis.lift,matrixBasis, changeRing, element,Algebra.algebraMap_eq_smul_one] <;>
    ring

end Density.Quat
