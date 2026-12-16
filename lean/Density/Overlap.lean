import Density.Poly.DirichletPuncturePolarLoop
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open SystolicGrowth Set Metric
open scoped UpperHalfPlane ContinuousMap
noncomputable section
namespace Density.Puncture

theorem pathConnected {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) [PathConnectedSpace B] : PathConnectedSpace A := by
  obtain ⟨h⟩ := e.left_inv
  refine ⟨Nonempty.map e.invFun inferInstance, fun x y => ?_⟩
  have ha (z : A) : Joined (e.invFun (e.toFun z)) z := ⟨h.evalAt z⟩
  exact (ha x).symm.trans (((PathConnectedSpace.joined _ _).map e.invFun.continuous).trans (ha y))

theorem oneTurn_generates {A : Type} [TopologicalSpace A] (e : Circle ≃ₕ A) (θ : Circle)
    (w : FundamentalGroup A (e.toFun θ)) :
    ∃ n : ℤ, (FundamentalGroup.map e.toFun θ (FundamentalGroup.fromPath ⟦circleOneTurnLoop θ⟧))^n = w := by
  have h : Function.Bijective (FundamentalGroup.map e.toFun θ) :=
    CategoryTheory.End.homEquiv.symm.bijective.comp
      (((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective
        (FundamentalGroupoid.mk θ) (FundamentalGroupoid.mk θ)).comp
          CategoryTheory.End.homEquiv.bijective)
  obtain ⟨y,rfl⟩ := h.2 w
  let c := circleFundamentalGroupEquivIntegers θ
  refine ⟨(c y).unop.toAdd, ?_⟩
  rw [← map_zpow]
  apply congrArg (FundamentalGroup.map e.toFun θ)
  apply c.injective
  rw [map_zpow,circleFundamentalGroupEquivIntegers_oneTurn]
  apply MulOpposite.unop_injective
  apply Multiplicative.toAdd.injective
  simp

variable {j : ℕ} (X : UnmarkedQuotient j) (o : ℍ)

abbrev outside : Set X.Carrier := {q | q ≠ (Quotient.mk'' o : X.Carrier)}

theorem outside_connected : IsPathConnected (outside X o) := by
  have hs : Function.Surjective (X.dirichletSpineRadialCircle o) :=
    (X.dirichletFrontierSpineProjection_surjective o).comp
      (X.dirichletBoundaryRadialHomeomorph o).symm.surjective
  have : PathConnectedSpace (X.dirichletBoundarySpine o) :=
    hs.pathConnectedSpace (X.dirichletSpineRadialCircle o).continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (pathConnected (X.dirichletSpineHomotopyEquiv o))

variable (R : ℝ) (hpos : 0 < R) (hR : 2 * R < X.systole)

include hpos hR in
theorem disk_contractible : ContractibleSpace (X.orbitBall o R) := by
  rw [← (X.orbitBallHomeomorph o R hR).contractibleSpace_iff,
    (UpperHalfPlane.isEmbedding_coe.homeomorphImage (ball o R)).contractibleSpace_iff]
  apply Convex.contractibleSpace
  · rw [UpperHalfPlane.image_coe_ball]
    exact convex_ball _ _
  · exact (nonempty_ball.mpr hpos).image _

abbrev overlap : Set X.Carrier := outside X o ∩ X.orbitBall o R

/-- Lift the punctured disk into the upper half-plane. -/
def annulus (hp : 0 < R) (hs : 2 * R < X.systole) :
    GluingPolarAnnulus o 0 R ≃ₜ ↥(overlap X o R) :=
  let b := X.orbitBallHomeomorph o R hs
  let f : GluingPolarAnnulus o 0 R → ball o R :=
    fun z => ⟨z.val, mem_ball'.mpr z.property.2⟩
  let g : ↥(overlap X o R) → X.orbitBall o R := fun q => ⟨q.val,q.property.2⟩
  { toFun := fun z => ⟨(b (f z)).val,by
      refine ⟨?_,(b (f z)).property⟩
      intro h
      have he : f z = (⟨o,mem_ball_self hp⟩ : ball o R) := b.injective (Subtype.ext h)
      exact (dist_pos.mp z.property.1) (congrArg Subtype.val he).symm⟩
    invFun := fun q => ⟨(b.symm (g q)).val,by
      refine ⟨dist_pos.mpr ?_,mem_ball'.mp (b.symm (g q)).property⟩
      exact (X.punctureBallLift o R hs ⟨q.val,q.property.2,q.property.1⟩).property.symm⟩
    left_inv := fun z => Subtype.ext (congrArg (fun x : ball o R => x.val) (b.symm_apply_apply (f z)))
    right_inv := fun q => Subtype.ext (congrArg (fun x : X.orbitBall o R => x.val) (b.apply_symm_apply (g q)))
    continuous_toFun := by
      have hf : Continuous f := continuous_subtype_val.subtype_mk _
      exact (continuous_subtype_val.comp (b.continuous.comp hf)).subtype_mk _
    continuous_invFun := by
      have hg : Continuous g := continuous_subtype_val.subtype_mk _
      exact (continuous_subtype_val.comp (b.symm.continuous.comp hg)).subtype_mk _ }

def circle (hp : 0 < R) (hs : 2 * R < X.systole) (d : Unit ≃ₕ ↥(Ioo (0:ℝ) R)) :
    Circle ≃ₕ ↥(overlap X o R) :=
  (Homeomorph.prodUnique Circle Unit).symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr d).trans
      (((gluingPolarCollarHomeomorph o 0 R le_rfl).symm.trans
        (annulus X o R hp hs)).toHomotopyEquiv))

theorem radius_choice (hp : 0 < R) : Nonempty (Unit ≃ₕ ↥(Ioo (0:ℝ) R)) := by
  have := (convex_Ioo (0:ℝ) R).contractibleSpace (nonempty_Ioo.mpr hp)
  exact ContractibleSpace.hequiv _ _

end Density.Puncture
