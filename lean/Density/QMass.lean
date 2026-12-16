import Density.QHits
import Density.DiskArea

open NumberField Module MeasureTheory Finset
open scoped NumberField MatrixGroups UpperHalfPlane Classical ENNReal
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [IsTotallyReal E]
    {σ : Places E} {b : 𝓞 E} {R : ℝ} [Fintype (normList E R)]

def Family.mass (F : Family b R) (σ : Places E) : ℝ :=
  ∑ a : normList E R, ((F.reps a).card : ℝ) * (128*R^2 / |evalInt σ a.val|)

theorem Family.area (F : Family b R) (s : Signature σ (-1) b) (hr : 0 < R) :
    ∑ i, volume (F.sets s i) ≤ ENNReal.ofReal (F.mass σ) := by
  rw [Family.mass,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    Fintype.sum_sigma]
  refine Finset.sum_le_sum fun a _ => ?_
  have hi : Function.Injective (evalInt σ) :=
    (realPlace σ).injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have ha : 0 < |evalInt σ a.val| :=
    abs_pos.mpr fun he => a.property.1 (hi (he.trans (map_zero _).symm))
  calc
    _ ≤ ∑ _ : ↥(F.reps a), ENNReal.ofReal (128*R^2 / |evalInt σ a.val|) := by
      refine Finset.sum_le_sum fun y _ => ?_
      change volume (tile s R y.val) ≤ _
      rw [tile_volume,(F.covers a).1 y.val y.property]
      refine (disk_area (by positivity)).trans_eq ?_
      congr 1
      ring
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]

end Density.Quat
