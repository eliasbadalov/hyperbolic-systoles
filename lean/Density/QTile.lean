import Density.QClasses
import Density.OrbitDisk

open NumberField Module Matrix UpperHalfPlane MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane Classical Pointwise
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [IsTotallyReal E] {σ : Places E} {b : 𝓞 E}

def Signature.gl (s : Signature σ (-1) b) (y : Order b) : GL (Fin 2) ℝ :=
  if h : (s.matrix y).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1

theorem Signature.gl_val (s : Signature σ (-1) b) (y : Order b) (hy : nrd y ≠ 0) :
    (s.gl y).val = s.matrix y := by
  have h : (s.matrix y).det ≠ 0 := by
    rw [s.det_matrix]
    have hi : Function.Injective (evalInt σ) :=
      (realPlace σ).injective.comp (FaithfulSMul.algebraMap_injective _ _)
    exact fun he => hy (hi (he.trans (map_zero _).symm))
  rw [gl,dite_eq_left h]
  rfl

def tile (s : Signature σ (-1) b) (R : ℝ) (y : Order b) : Set ℍ :=
  (s.gl y)⁻¹ • disk (4*R^2 / |evalInt σ (nrd y)|)

theorem compact_tile (s : Signature σ (-1) b) (R : ℝ) (y : Order b) :
    IsCompact (tile s R y) :=
  (disk_compact _).image (continuous_const_smul (s.gl y)⁻¹)

theorem tile_volume (s : Signature σ (-1) b) (R : ℝ) (y : Order b) :
    volume (tile s R y) = volume (disk (4*R^2 / |evalInt σ (nrd y)|)) :=
  measure_smul volume _ _

theorem tile_entry (s : Signature σ (-1) b) (z : ℍ) {R : ℝ}
    {y : Order b} (hy : nrd y ≠ 0) (u : Ones (-1) b)
    (h : ∀ i j, |(s.matrix (y*u.val) * z.toSL2R.val) i j| ≤ R) :
    s.action u • z ∈ tile s R y := by
  let A := s.gl y * (SpecialLinearGroup.toGL (s.action u) * SpecialLinearGroup.toGL z.toSL2R)
  have he : A.val = s.matrix (y*u.val) * z.toSL2R.val := by
    change (s.gl y).val * ((s.action u).val * z.toSL2R.val) = _
    rw [s.gl_val y hy, ← mul_assoc, map_mul]
    rfl
  have hd : A.det.val = evalInt σ (nrd y) := by
    change (A.val).det = _
    rw [he, Matrix.det_mul, z.toSL2R.det_coe, mul_one, map_mul,Matrix.det_mul,s.det_matrix]
    change _ * (s.action u).val.det = _
    rw [(s.action u).det_coe,mul_one]
  have ha := disk_entry A (R := R) (fun i j => by rw [he]; exact h i j)
  rw [hd] at ha
  change (s.gl y * (SpecialLinearGroup.toGL (s.action u) * SpecialLinearGroup.toGL z.toSL2R)) •
    (I:ℍ) ∈ _ at ha
  rw [mul_smul,mul_smul] at ha
  change (s.gl y) • (s.action u • (z.toSL2R • I)) ∈ _ at ha
  rw [UpperHalfPlane.toSL2R_smul_I] at ha
  exact ⟨_,ha,inv_smul_smul _ _⟩

end Density.Quat
