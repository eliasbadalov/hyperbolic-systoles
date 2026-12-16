/- Adapted locally from SystolicGrowth, BuserSarnak/BuserSarnakProjectivePostConeRootWordNielsen.lean.
   Imports, namespace, scope and Lean 4.35 compatibility edited for TransferLean. -/
module

public import Transfer.Sew.SystolicCore

@[expose] public section

/-!
# Elementary Nielsen normalizations of the direct root word

The post-cone tree calculation reduces the projective presentation to one
explicit root word.  This module supplies the algebraic certificate language
for the remaining global chord-diagram argument: elementary Nielsen shears
and a free-group equivalence carrying that root word to the standard surface
relator.
-/

namespace SystolicGrowth.Sewn

noncomputable section



variable {X : Type*} [DecidableEq X]

/-- The forward elementary Nielsen map sending `a` to `a * b`. -/
def freeGroupNielsenShearForward (a b : X) : X → FreeGroup X :=
  fun x => if x = a then FreeGroup.of a * FreeGroup.of b else FreeGroup.of x

/-- The inverse elementary Nielsen map sending `a` to `a * b⁻¹`. -/
def freeGroupNielsenShearInverse (a b : X) : X → FreeGroup X :=
  fun x => if x = a then FreeGroup.of a * (FreeGroup.of b)⁻¹ else FreeGroup.of x

/-- The elementary Nielsen automorphism `a ↦ a b`, fixing all other
generators. -/
noncomputable def freeGroupNielsenShearEquiv (a b : X) (hab : a ≠ b) :
    FreeGroup X ≃* FreeGroup X where
  toFun := FreeGroup.lift (freeGroupNielsenShearForward a b)
  invFun := FreeGroup.lift (freeGroupNielsenShearInverse a b)
  left_inv := by
    intro w
    have hcomp :
        (FreeGroup.lift (freeGroupNielsenShearInverse a b)).comp
            (FreeGroup.lift (freeGroupNielsenShearForward a b)) =
          MonoidHom.id (FreeGroup X) := by
      apply FreeGroup.ext_hom
      intro x
      by_cases hx : x = a
      · subst x
        have hba : b ≠ a := Ne.symm hab
        simp [freeGroupNielsenShearForward, freeGroupNielsenShearInverse, hba]
      · simp [freeGroupNielsenShearForward, freeGroupNielsenShearInverse, hx]
    exact congrArg (fun f : FreeGroup X →* FreeGroup X => f w) hcomp
  right_inv := by
    intro w
    have hcomp :
        (FreeGroup.lift (freeGroupNielsenShearForward a b)).comp
            (FreeGroup.lift (freeGroupNielsenShearInverse a b)) =
          MonoidHom.id (FreeGroup X) := by
      apply FreeGroup.ext_hom
      intro x
      by_cases hx : x = a
      · subst x
        have hba : b ≠ a := Ne.symm hab
        simp [freeGroupNielsenShearForward, freeGroupNielsenShearInverse, hba]
      · simp [freeGroupNielsenShearForward, freeGroupNielsenShearInverse, hx]
    exact congrArg (fun f : FreeGroup X →* FreeGroup X => f w) hcomp
  map_mul' := by
    intro u v
    simp

@[simp] theorem freeGroupNielsenShearEquiv_apply_source
    (a b : X) (hab : a ≠ b) :
    freeGroupNielsenShearEquiv a b hab (FreeGroup.of a) =
      FreeGroup.of a * FreeGroup.of b := by
  simp [freeGroupNielsenShearEquiv, freeGroupNielsenShearForward]

@[simp] theorem freeGroupNielsenShearEquiv_apply_of_ne_source
    (a b x : X) (hab : a ≠ b) (hx : x ≠ a) :
    freeGroupNielsenShearEquiv a b hab (FreeGroup.of x) = FreeGroup.of x := by
  simp [freeGroupNielsenShearEquiv, freeGroupNielsenShearForward, hx]

/-- The elementary Nielsen map which inverts one generator and fixes the
remaining generators. -/
def freeGroupNielsenInversionMap (a : X) : X → FreeGroup X :=
  fun x => if x = a then (FreeGroup.of a)⁻¹ else FreeGroup.of x

/-- The elementary Nielsen automorphism which inverts `a` and fixes every
other generator. -/
noncomputable def freeGroupNielsenInversionEquiv (a : X) : FreeGroup X ≃* FreeGroup X where
  toFun := FreeGroup.lift (freeGroupNielsenInversionMap a)
  invFun := FreeGroup.lift (freeGroupNielsenInversionMap a)
  left_inv := by
    intro w
    have hcomp :
        (FreeGroup.lift (freeGroupNielsenInversionMap a)).comp
            (FreeGroup.lift (freeGroupNielsenInversionMap a)) =
          MonoidHom.id (FreeGroup X) := by
      apply FreeGroup.ext_hom
      intro x
      by_cases hx : x = a
      · subst x
        simp [freeGroupNielsenInversionMap]
      · simp [freeGroupNielsenInversionMap, hx]
    exact congrArg (fun f : FreeGroup X →* FreeGroup X => f w) hcomp
  right_inv := by
    intro w
    have hcomp :
        (FreeGroup.lift (freeGroupNielsenInversionMap a)).comp
            (FreeGroup.lift (freeGroupNielsenInversionMap a)) =
          MonoidHom.id (FreeGroup X) := by
      apply FreeGroup.ext_hom
      intro x
      by_cases hx : x = a
      · subst x
        simp [freeGroupNielsenInversionMap]
      · simp [freeGroupNielsenInversionMap, hx]
    exact congrArg (fun f : FreeGroup X →* FreeGroup X => f w) hcomp
  map_mul' := by
    intro u v
    simp

@[simp] theorem freeGroupNielsenInversionEquiv_apply_source (a : X) :
    freeGroupNielsenInversionEquiv a (FreeGroup.of a) = (FreeGroup.of a)⁻¹ := by
  simp [freeGroupNielsenInversionEquiv, freeGroupNielsenInversionMap]

@[simp] theorem freeGroupNielsenInversionEquiv_apply_of_ne_source
    (a x : X) (hx : x ≠ a) :
    freeGroupNielsenInversionEquiv a (FreeGroup.of x) = FreeGroup.of x := by
  simp [freeGroupNielsenInversionEquiv, freeGroupNielsenInversionMap, hx]

/-- One elementary Nielsen move.  Permutations can be absorbed into the
final generator renaming, so the program language needs only shears and
single-generator inversions. -/
inductive FreeGroupNielsenMove (X : Type*) where
  | shear (a b : X) (hab : a ≠ b)
  | inversion (a : X)

namespace FreeGroupNielsenMove

/-- Interpret an elementary move as its proved free-group automorphism. -/
noncomputable def toEquiv {X : Type*} :
    FreeGroupNielsenMove X → FreeGroup X ≃* FreeGroup X
  | .shear a b hab => by
      classical
      exact freeGroupNielsenShearEquiv a b hab
  | .inversion a => by
      classical
      exact freeGroupNielsenInversionEquiv a

end FreeGroupNielsenMove

/- A finite ordered program of elementary Nielsen moves. -/
namespace FreeGroupNielsenProgram

noncomputable def toEquiv {X : Type*} :
    List (FreeGroupNielsenMove X) → FreeGroup X ≃* FreeGroup X
  | [] => MulEquiv.refl _
  | move :: moves => (FreeGroupNielsenMove.toEquiv move).trans (toEquiv moves)

@[simp] theorem toEquiv_nil {X : Type*} :
    toEquiv ([] : List (FreeGroupNielsenMove X)) = MulEquiv.refl _ :=
  rfl

@[simp] theorem toEquiv_cons {X : Type*}
    (move : FreeGroupNielsenMove X) (moves : List (FreeGroupNielsenMove X)) :
    toEquiv (move :: moves) =
      (FreeGroupNielsenMove.toEquiv move).trans (toEquiv moves) :=
  rfl

end FreeGroupNielsenProgram
end
end SystolicGrowth.Sewn
