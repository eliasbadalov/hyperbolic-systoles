import EveryGenus37.SlitContract

/-! The deck action on all slit coordinates simultaneously. -/

open Density Set
open scoped UpperHalfPlane Classical

noncomputable section
namespace EveryGenus37.Banks
open Slit

variable {p : ℕ} {ι : Type}

abbrev Sheet (X : Surface p) (a : ι → Frames) (L : ℝ) :=
  ↥(Many (translates X a) L)

theorem transported_cut {w : Frames} {L : ℝ} {z : ℍ} {q : AddCircle L}
    (γ : Frames) (h : (z,q) ∈ Cut w L) :
    (γ • z,q) ∈ Cut (γ * w) L := by
  have he : param (γ * w) L (γ • z) = param w L z := by
    simp only [param, coordinate, path, mul_smul, dist_smul]
  simp only [Cut, mem_ofPred_eq, mul_inv_rev, mul_smul, inv_smul_smul, he]
  exact h

variable (X : Surface p) (a : ι → Frames) (L : ℝ)

def move (γ : X.Γ) (x : Sheet X a L) : Sheet X a L :=
  ⟨(γ • x.val.1, fun k => x.val.2 (k.1, γ⁻¹ * k.2)), by
    rintro ⟨i,δ⟩
    have h := transported_cut (γ : Frames) (x.property (i,γ⁻¹ * δ))
    have he : (γ : Frames) * translates X a (i,γ⁻¹ * δ) = translates X a (i,δ) := by
      simp only [translates, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, mul_inv_cancel,
        one_mul]
    rw [he] at h
    exact h⟩

theorem move_one (x : Sheet X a L) : move X a L 1 x = x := by
  apply Subtype.ext
  simp only [move, one_smul, inv_one, one_mul, Prod.mk.eta]

theorem move_mul (γ δ : X.Γ) (x : Sheet X a L) :
    move X a L (γ * δ) x = move X a L γ (move X a L δ x) := by
  apply Subtype.ext
  simp only [move, mul_smul, mul_inv_rev, mul_assoc]

theorem move_continuous (γ : X.Γ) : Continuous (move X a L γ) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi ?_)) _
  · exact (continuous_fst.comp continuous_subtype_val).const_smul γ
  · intro k
    exact (continuous_apply (k.1, γ⁻¹ * k.2)).comp (continuous_snd.comp continuous_subtype_val)

def deck (γ : X.Γ) : Sheet X a L ≃ₜ Sheet X a L where
  toFun := move X a L γ
  invFun := move X a L γ⁻¹
  left_inv x := by rw [← move_mul, inv_mul_cancel, move_one]
  right_inv x := by rw [← move_mul, mul_inv_cancel, move_one]
  continuous_toFun := move_continuous _ _ _ _
  continuous_invFun := move_continuous _ _ _ _

theorem deck_one (x : Sheet X a L) : deck X a L 1 x = x := move_one _ _ _ x

theorem deck_mul (γ δ : X.Γ) (x : Sheet X a L) :
    deck X a L (γ * δ) x = deck X a L γ (deck X a L δ x) := move_mul _ _ _ γ δ x

theorem deck_fst (γ : X.Γ) (x : Sheet X a L) :
    (deck X a L γ x).val.1 = γ • x.val.1 := rfl

theorem deck_snd (γ : X.Γ) (x : Sheet X a L) (i : ι) (δ : X.Γ) :
    (deck X a L γ x).val.2 (i,γ * δ) = x.val.2 (i,δ) := by
  change x.val.2 (i,γ⁻¹ * (γ * δ)) = _
  rw [inv_mul_cancel_left]

scoped instance sheetAction : MulAction X.Γ (Sheet X a L) where
  smul := move X a L
  one_smul := move_one X a L
  mul_smul := move_mul X a L

scoped instance sheetContinuous : ContinuousConstSMul X.Γ (Sheet X a L) :=
  ⟨move_continuous X a L⟩

scoped instance sheetFree : IsCancelSMul X.Γ (Sheet X a L) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun γ x h =>
    X.free γ x.val.1 (congrArg (fun y : Sheet X a L => y.val.1) h))

variable {X a L}

theorem boundary_coord {W : ι → Frames} [DecidableEq ι] (hL : 0 < L)
    (hd : DisjointCuts W L) (i : ι) (q : AddCircle L) :
    (boundaryMany hL hd i q).val.2 i = q := by
  exact congrArg (fun y : Cut (W i) L => y.val.2)
    (DFunLike.congr_fun (forget_boundary hL hd i) q)

theorem eq_boundary {W : ι → Frames} [DecidableEq ι] (hL : 0 < L)
    (hd : DisjointCuts W L) (i : ι) (q : AddCircle L) (x : Many W L)
    (hz : x.val.1 = path (W i) ‖q‖) (hc : x.val.2 i = q) :
    x = boundaryMany hL hd i q := by
  apply Subtype.ext
  refine Prod.ext hz (funext fun j => ?_)
  by_cases h : j = i
  · subst j
    exact hc.trans (boundary_coord hL hd i q).symm
  have hq : ‖q‖ ∈ Icc 0 (L / 2) := ⟨norm_nonneg _, by
    simpa only [abs_of_pos hL] using AddCircle.norm_le_half_period L (x := q) hL.ne'⟩
  have hu {s : AddCircle L} := canonical_unique (q := s) hL (hd i j (Ne.symm h) _ hq)
  have he := x.property j
  rw [hz] at he
  exact (hu he).symm.trans (hu ((boundaryMany hL hd i q).property j))

theorem deck_boundary (hL : 0 < L) (hd : DisjointCuts (translates X a) L)
    (γ : X.Γ) (i : ι) (δ : X.Γ) (q : AddCircle L) :
    deck X a L γ (boundaryMany hL hd (i,δ) q) = boundaryMany hL hd (i,γ * δ) q := by
  apply eq_boundary
  · rw [deck_fst]
    change (γ : Frames) • (((δ : Frames) * a i) • vertical ‖q‖) =
      (((γ * δ : X.Γ) : Frames) * a i) • vertical ‖q‖
    rw [Subgroup.coe_mul, mul_assoc, mul_smul (γ : Frames)]
  · rw [deck_snd, boundary_coord]

end EveryGenus37.Banks
