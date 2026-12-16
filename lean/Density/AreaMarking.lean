import Density.PolygonEuler
import Density.Overlap
import Density.Fill
import Density.Poly.OrientableWicksElementaryNormalization
import Density.Poly.SurfaceBoundaryGraphWicksAssembly
import Density.Poly.SurfaceOnePunctureFreePresentation
import Density.ArithmeticArea
import Mathlib.Algebra.Group.Equiv.Opposite

open SystolicGrowth Set Metric MeasureTheory
open scoped UpperHalfPlane ContinuousMap MatrixGroups
noncomputable section
namespace Density.Puncture
variable {j : ℕ} (X : UnmarkedQuotient j) (o : ℍ)

/-- The covering theorem identifies the actual fundamental group.
The opposite is removed by inversion. -/
theorem covering (x : X.Carrier) : Nonempty (X.deckGroup ≃* FundamentalGroup X.Carrier x) := by
  let : IsCancelSMul X.deckGroup ℍ := isCancelSMul_iff_eq_one_of_smul_eq.mpr X.free
  let f : ℍ → X.Carrier := Quotient.mk (MulAction.orbitRel X.deckGroup ℍ)
  have h : IsQuotientCoveringMap f X.deckGroup :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  obtain ⟨z,hz⟩ := Quotient.mk_surjective x
  exact ⟨(MulEquiv.inv' X.deckGroup).trans
    (h.fundamentalGroupEquiv (⟨z,hz⟩ : f ⁻¹' {x})).symm⟩

theorem lengths_nonempty : X.translationLengths.Nonempty := by
  by_contra he
  obtain ⟨K,hK,hcover⟩ := X.exists_compact_covering
  have heq : K = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨γ,hγ⟩ := hcover z
    have h1 : γ = 1 := by
      by_contra hn
      exact he ⟨_,γ,hn,z,rfl⟩
    rwa [h1,one_smul] at hγ
  rw [heq] at hK
  exact NoncompactSpace.noncompact_univ hK

/-- Recover the deck group by killing the genuine peripheral loop. -/
theorem kill_turn (R : ℝ) (hp : 0 < R) (hs : 2 * R < X.systole)
    (d : Unit ≃ₕ ↥(Ioo (0:ℝ) R)) (θ : Circle)
    (hr : 0 < (d.toFun ()).val) (hsmall : 2 * (d.toFun ()).val < X.systole)
    {g : ℕ} (e : FundamentalGroup (X.CenterPuncturedCarrier o)
      (X.dirichletPuncturePolarCircle o (d.toFun ()).val hr hsmall θ) ≃* FreeGroup (Handle g))
    (he : e (FundamentalGroup.fromPath
      ⟦X.dirichletPuncturePolarOneTurn o (d.toFun ()).val hr hsmall θ⟧) = relator g) :
    Nonempty (X.deckGroup ≃* Density.SurfaceGroup g) := by
  let U := outside X o
  let V := X.orbitBall o R
  let a := circle X o R hp hs d
  let x : ↥(U ∩ V) := a.toFun θ
  let z := FundamentalGroup.map a.toFun θ (FundamentalGroup.fromPath ⟦circleOneTurnLoop θ⟧)
  have hu : IsOpen U := isClosed_singleton.isOpen_compl
  have hv : IsOpen V := X.isOpen_orbitBall o R
  have hc : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases h : q = (Quotient.mk'' o : X.Carrier)
    · subst q; exact Or.inr ⟨o,mem_ball_self hp,rfl⟩
    exact Or.inl h
  have : ContractibleSpace V := disk_contractible X o R hp hs
  have hq : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hi : IsPathConnected (U ∩ V) := isPathConnected_iff_pathConnectedSpace.mpr
    (pathConnected a.symm)
  obtain ⟨p⟩ := Fill.fill hu hv hc (outside_connected X o) hq hi x inferInstance e z
    (oneTurn_generates a θ) (relator g) he
  obtain ⟨c⟩ := covering X x.val
  exact ⟨c.trans p⟩

open Vendored.RiemannDynamics

/-- Extract genus from the normal form. No genus or pre-existing
deck-group marking is used at any step. -/
theorem mark_area (hs : 0 < X.systole) :
    ∃ g : ℕ, 2 ≤ g ∧ Nonempty (X.deckGroup ≃* Density.SurfaceGroup g) ∧
      (volume (dirichletDomain X.deckGroup o)).toReal = 4 * Real.pi * ((g:ℝ)-1) := by
  classical
  let B := X.dirichletBoundarySegments o
  let C := B.intrinsicBoundaryWicksCertificate_of_treeSplicedOneOrbit
    B.intrinsicBoundaryTreeSplicedVertexPerm_oneOrbit
  obtain ⟨g,moves,rename,hnorm⟩ := C.exists_elementary_normalization
  have hg : Fintype.card B.IntrinsicBoundaryNonTreeEdge = 2*g := by
    rw [Fintype.card_congr rename]
    simp [SurfaceGenerator,mul_comm]
  obtain ⟨hg',ha⟩ := B.area_of_rank hg
  refine ⟨g,hg',?_,ha⟩
  let R := X.systole / 4
  have hp : 0 < R := by unfold R; linarith
  have hR : 2 * R < X.systole := by unfold R; linarith
  obtain ⟨d⟩ := radius_choice R hp
  let r := (d.toFun ()).val
  have hr : 0 < r := (d.toFun ()).property.1
  have hsmall : 2 * r < X.systole := by unfold r; linarith [(d.toFun ()).property.2]
  let e := (B.intrinsicBoundaryPunctureFundamentalGroupFreeEquiv r hr hsmall).trans
    ((FreeGroupNielsenProgram.toEquiv moves).trans (FreeGroup.freeGroupCongr rename))
  apply kill_turn X o R hp hR d (B.intrinsicBoundaryAngularVertices 0) hr hsmall e
  change FreeGroup.freeGroupCongr rename (FreeGroupNielsenProgram.toEquiv moves
    (B.intrinsicBoundaryPunctureFundamentalGroupFreeEquiv r hr hsmall
      (FundamentalGroup.fromPath ⟦X.dirichletPuncturePolarOneTurn o r hr hsmall
        (B.intrinsicBoundaryAngularVertices 0)⟧))) = _
  rw [B.intrinsicBoundaryPunctureFundamentalGroupFreeEquiv_polarOneTurn]
  exact hnorm

end Density.Puncture

namespace Density

/-- An unmarked cocompact subgroup with a uniform displacement gap
has a surface marking and the corresponding area. -/
theorem surface_area : SurfaceAreaInput := by
  intro Γ hc h
  obtain ⟨t,ht,lower⟩ := h
  have free : ∀ γ : Γ, ∀ z : ℍ, γ • z = z → γ = 1 := by
    intro γ z h
    by_contra hγ
    have hpos := ht.trans (lower γ hγ z)
    rw [h,dist_self] at hpos
    exact lt_irrefl _ hpos
  have hd : IsDiscrete (Γ : Set SL(2, ℝ)) := by
    apply isDiscrete_iff_discreteTopology.mpr
    change DiscreteTopology Γ
    apply discreteTopology_of_isOpen_singleton_one
    have heq : ({1} : Set Γ) = {γ : Γ | dist UpperHalfPlane.I
        ((γ : SL(2, ℝ)) • UpperHalfPlane.I) < t} := by
      ext γ
      change γ = 1 ↔ dist UpperHalfPlane.I (γ • UpperHalfPlane.I) < t
      constructor
      · rintro rfl
        simpa using ht
      · intro h
        by_contra hγ
        exact (not_lt_of_ge (lower γ hγ UpperHalfPlane.I).le) h
    rw [heq]
    exact isOpen_lt (continuous_const.dist (continuous_subtype_val.smul continuous_const))
      continuous_const
  let X : UnmarkedQuotient 0 := ⟨Γ,hd,free,hc⟩
  have hs := ht.trans_le (X.le_systole_of_displacement_lower t (Puncture.lengths_nonempty X)
    (fun γ hγ z => (lower γ hγ z).le))
  obtain ⟨g,hg,hmark,ha⟩ := Puncture.mark_area X UpperHalfPlane.I hs
  exact ⟨g,_,hg,hmark,X.dirichletDomain_isFundamentalDomain UpperHalfPlane.I,ha⟩

theorem density_of_ranks (ranks : Tower.RankInput) : DensityTheorem :=
  density_from_ranks ranks surface_area

theorem density_of_tower (tower : RealTowerInput) : DensityTheorem :=
  density_from_tower tower surface_area

end Density
