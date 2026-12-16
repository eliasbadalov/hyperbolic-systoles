import Density.QEmbedding
import Density.QParameter

open NumberField Module Matrix Finset
open scoped NumberField Classical MatrixGroups
noncomputable section
namespace Density.Quat

abbrev Frame := Matrix (Fin 4) (Fin 4) ℝ

def splitFrame (t : ℝ) : Frame :=
  !![1,0,t,0; 0,-1,0,t; 0,1,0,t; 1,0,-t,0]

def rightFrame (g : SL(2,ℝ)) : Frame :=
  !![g 0 0,g 1 0,0,0; g 0 1,g 1 1,0,0; 0,0,g 0 0,g 1 0; 0,0,g 0 1,g 1 1]

def definiteFrame (t : ℝ) : Frame := diagonal ![1,1,t,t]

theorem det_split (t : ℝ) : (splitFrame t).det = -4*t^2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,splitFrame,Matrix.det_fin_three,Fin.succAbove]
  ring

theorem det_right (g : SL(2,ℝ)) : (rightFrame g).det = 1 := by
  have he := g.det_coe
  rw [Matrix.det_fin_two] at he
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,rightFrame,Matrix.det_fin_three,Fin.succAbove]
  linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * he

theorem det_definite (t : ℝ) : (definiteFrame t).det = t^2 := by
  simp [definiteFrame, Matrix.det_diagonal, Fin.prod_univ_succ, pow_two]

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {σ : Places E} {b : 𝓞 E}

/-- At the split place take the four entries of the right translate.
At every other place use coordinates for the positive definite norm. -/
def frame (σ : Places E) (b : 𝓞 E) (g : SL(2,ℝ)) (τ : Places E) : Frame :=
  if τ = σ then rightFrame g * splitFrame (Real.sqrt (evalInt σ b))
  else definiteFrame (Real.sqrt (-evalInt τ b))

def frameMat (σ : Places E) (b : 𝓞 E) (g : SL(2,ℝ)) : Matrix (Axis E) (Axis E) ℝ :=
  blockDiagonal (frame σ b g) * fourEmb E

omit [NumberField E] in
theorem det_frame (s : Signature σ (-1) b) (g : SL(2,ℝ)) (τ : Places E) :
    |(frame σ b g τ).det| = (if τ = σ then 4 else 1) * ‖τ b‖ := by
  rw [frame,norm_eq_eval]
  split
  · subst τ
    rw [det_mul,det_right,one_mul,det_split,Real.sq_sqrt s.split.le,
      abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  · rename_i ht
    have h := (s.definite τ ht).2
    rw [det_definite,Real.sq_sqrt (neg_pos.mpr h).le,abs_neg,one_mul]

theorem det_frameMat (s : Signature σ (-1) b) (g : SL(2,ℝ)) :
    |(frameMat σ b g).det| =
      4 * ((Ideal.span {b}).absNorm:ℝ) * (discr E).natAbs^2 := by
  rw [frameMat,det_mul,abs_mul,det_blockDiagonal,det_four,abs_pow,
    ← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast, Finset.abs_prod]
  simp_rw [det_frame s g]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (mem_univ _),
    absNorm_embedding_product]

end Density.Quat
