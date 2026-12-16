import Density.QPlaces
import Density.TraceBasis
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

open NumberField Module Matrix Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

abbrev Places (E : Type) [Field E] := E →+* ℂ

def integralBasis : Basis (Places E) ℤ (𝓞 E) :=
  (RingOfIntegers.basis E).reindex (Fintype.equivOfCardEq
    ((finrank_eq_card_basis (RingOfIntegers.basis E)).symm.trans
      ((RingOfIntegers.rank E).trans (Embeddings.card E ℂ).symm)))

def embedMat : Matrix (Places E) (Places E) ℝ :=
  Matrix.of fun τ i => evalInt τ (integralBasis E i)

theorem trace_square :
    (embedMat E)ᵀ * embedMat E =
      (Int.castRingHom ℝ).mapMatrix (Algebra.traceMatrix ℤ (integralBasis E)) := by
  ext i j
  rw [Matrix.mul_apply,RingHom.mapMatrix_apply, Matrix.map_apply,
    Algebra.traceMatrix_apply,Algebra.traceForm_apply, Int.coe_castRingHom]
  change (∑ τ : Places E, (τ ((integralBasis E i):E)).re * (τ ((integralBasis E j):E)).re) = _
  rw [← Box.trace_real]
  have h := Algebra.coe_trace_int (K := E) (integralBasis E i * integralBasis E j)
  simpa only [Rat.cast_intCast] using! congrArg (fun z : ℚ => (z:ℝ)) h.symm

theorem det_embed : (embedMat E).det^2 = (discr E:ℝ) := by
  rw [pow_two]
  have h := congrArg Matrix.det (trace_square E)
  rw [Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, ← Algebra.discr_def,
    NumberField.discr_eq_discr] at h
  exact h

abbrev Axis (E : Type) [Field E] := Fin 4 × Places E

def fourEmb : Matrix (Axis E) (Axis E) ℝ :=
  reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
    (blockDiagonal (fun _ : Fin 4 => embedMat E))

theorem det_four : (fourEmb E).det = (discr E:ℝ)^2 := by
  rw [fourEmb,det_reindex_self,det_blockDiagonal,prod_const,card_univ,Fintype.card_fin,
    show (4:ℕ) = 2*2 by decide,pow_mul,det_embed]

omit [NumberField E] [IsTotallyReal E] in
theorem blocks_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (M : β → Matrix α α ℝ) (z : α × β → ℝ) (i : α) (k : β) :
    (blockDiagonal M *ᵥ z) (i,k) = (M k *ᵥ (fun j => z (j,k))) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul]

variable {E}

def coordinate (z : Axis E → ℤ) (i : Fin 4) : 𝓞 E :=
  ∑ j, z (i,j) • integralBasis E j

theorem four_apply (z : Axis E → ℤ) (i : Fin 4) (τ : Places E) :
    (fourEmb E *ᵥ (fun t => (z t:ℝ))) (i,τ) = evalInt τ (coordinate z i) := by
  simp [fourEmb,coordinate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,
    embedMat,zsmul_eq_mul,mul_comm]

end Density.Quat
