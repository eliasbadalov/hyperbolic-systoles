/- Adapted for DensityLean from SystolicGrowth, Core/SystolicCore.lean.
   Local imports and compatibility edits. The quotient is unmarked throughout. -/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

open Filter Set UpperHalfPlane
open scoped MatrixGroups Pointwise UpperHalfPlane commutatorElement

namespace SystolicGrowth

/-! ## Closed hyperbolic surfaces and their systoles

We use the uniformization description of an oriented closed hyperbolic surface:
it is a quotient of the Poincaré upper half-plane by a free, discrete,
cocompact subgroup of `SL(2, ℝ)`.  Mathlib supplies both the Poincaré metric on
`ℍ` and the isometric action of `SL(2, ℝ)` on it.
-/

/-- The two standard generators `aᵢ, bᵢ` associated to the `i`-th handle of
an orientable surface of genus `g`. -/
abbrev SurfaceGenerator (g : ℕ) := Fin g × Bool

/-- The relator `∏ᵢ [aᵢ,bᵢ]` in the usual presentation of the fundamental
group of a closed orientable surface of genus `g`.

We use a list, rather than a finset, because multiplication in a free group is
not commutative. -/
def surfaceRelator (g : ℕ) : FreeGroup (SurfaceGenerator g) :=
  (List.ofFn fun i : Fin g ↦
    ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

/-- The standard group
`⟨a₁,b₁,…,a_g,b_g ∣ ∏ᵢ [aᵢ,bᵢ] = 1⟩` of a closed orientable
surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) := PresentedGroup ({surfaceRelator g} : Set _)
/-- For a properly discontinuous action on a proper metric space, every orbit
contains a point minimizing its distance to a prescribed basepoint. -/
theorem exists_smul_minimizing_distance
    {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X]
    [ProperlyDiscontinuousSMul G X] (o x : X) :
    ∃ g : G, ∀ h : G, dist o (g • x) ≤ dist o (h • x) := by
  let S : Set G := {g | dist o (g • x) ≤ dist o x}
  have hSfinite : S.Finite := by
    apply (finite_disjoint_inter_image (Γ := G)
      (K := ({x} : Set X)) (L := Metric.closedBall o (dist o x))
      isCompact_singleton (isCompact_closedBall o (dist o x))).subset
    intro g hg
    change dist o (g • x) ≤ dist o x at hg
    refine ⟨g • x, ⟨?_, Metric.mem_closedBall.mpr (by simpa [dist_comm] using hg)⟩⟩
    exact ⟨x, Set.mem_singleton x, rfl⟩
  have hSne : S.Nonempty := by
    refine ⟨1, ?_⟩
    simp [S]
  obtain ⟨g, hgS, hgmin⟩ := Set.exists_min_image S
    (fun h : G ↦ dist o (h • x)) hSfinite hSne
  refine ⟨g, fun h ↦ ?_⟩
  by_cases hhS : h ∈ S
  · exact hgmin h hhS
  · exact hgS.trans (le_of_not_ge hhS)

/-- An unmarked compact quotient. The parameter is only an index for the
polygon API. It carries no geometric information. -/
structure UnmarkedQuotient (g : ℕ) where
  /-- The group of orientation-preserving deck transformations. -/
  deckGroup : Subgroup SL(2, ℝ)
  /-- The deck group is discrete in `SL(2, ℝ)`. -/
  discrete : IsDiscrete (deckGroup : Set SL(2, ℝ))
  /-- No nonidentity deck transformation fixes a point of the hyperbolic plane. -/
  free : ∀ γ : deckGroup, ∀ z : ℍ, γ • z = z → γ = 1
  /-- The quotient by the deck group is compact. -/
  compactQuotient :
    IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient deckGroup ℍ))

namespace UnmarkedQuotient

/-- The topology inherited by the deck group is discrete. -/
instance {g : ℕ} (X : UnmarkedQuotient g) : DiscreteTopology X.deckGroup :=
  isDiscrete_iff_discreteTopology.mp X.discrete

/-- Deck transformations act by isometries of the Poincaré metric. -/
instance {g : ℕ} (X : UnmarkedQuotient g) :
    IsIsometricSMul X.deckGroup ℍ :=
  ⟨fun γ ↦ isometry_smul ℍ (γ : SL(2, ℝ))⟩

/-- A closed hyperbolic surface's deck group acts properly discontinuously on
the Poincaré upper half-plane. -/
instance {g : ℕ} (X : UnmarkedQuotient g) :
    ProperlyDiscontinuousSMul X.deckGroup ℍ := by
  infer_instance

/-- The underlying topological quotient of a closed hyperbolic surface. -/
abbrev Carrier {g : ℕ} (X : UnmarkedQuotient g) :=
  MulAction.orbitRel.Quotient X.deckGroup ℍ

/-- The compactness field can be installed locally as the standard
`CompactSpace` instance expected by quotient-geometry libraries. -/
theorem carrierCompactSpace {g : ℕ}
    (X : UnmarkedQuotient g) : CompactSpace X.Carrier :=
  ⟨X.compactQuotient⟩

/-- Freeness in the fixed-point formulation commonly used for Fuchsian
groups: an element fixing one point fixes every point (and is the identity). -/
theorem fixes_every_point_of_exists_fixed_point {g : ℕ}
    (X : UnmarkedQuotient g) (gamma : X.deckGroup)
    (hfixed : ∃ z : ℍ, gamma • z = z) : ∀ z : ℍ, gamma • z = z := by
  obtain ⟨z, hz⟩ := hfixed
  have hgamma : gamma = 1 := X.free gamma z hz
  subst gamma
  simp

/-- Translation lengths of nonidentity deck transformations.

For a cocompact torsion-free Fuchsian group these are precisely the lengths
whose infimum is the length of the shortest noncontractible closed geodesic in
the quotient. -/
def translationLengths {g : ℕ} (X : UnmarkedQuotient g) : Set ℝ :=
  { length | ∃ γ : X.deckGroup, γ ≠ 1 ∧ ∃ z : ℍ, length = dist z (γ • z) }

/-- Translation lengths are bounded below by zero. -/
theorem translationLengths_bddBelow {g : ℕ} (X : UnmarkedQuotient g) :
    BddBelow X.translationLengths := by
  refine ⟨0, ?_⟩
  rintro length ⟨γ, hγ, z, rfl⟩
  exact dist_nonneg


/-- The systole of a closed hyperbolic surface: the infimum of the translation
lengths of its nonidentity deck transformations. -/
noncomputable def systole {g : ℕ} (X : UnmarkedQuotient g) : ℝ :=
  sInf X.translationLengths

/-- The systole is no larger than the displacement of any point by a
nonidentity deck transformation. -/
theorem systole_le_displacement {g : ℕ} (X : UnmarkedQuotient g)
    (γ : X.deckGroup) (hγ : γ ≠ 1) (z : ℍ) :
    X.systole ≤ dist z (γ • z) := by
  rw [systole]
  exact csInf_le X.translationLengths_bddBelow ⟨γ, hγ, z, rfl⟩

/-- A uniform lower bound for all nontrivial deck-transformation displacements
is a lower bound for the systole. -/
theorem le_systole_of_displacement_lower {g : ℕ} (X : UnmarkedQuotient g)
    (L : ℝ) (hnonempty : X.translationLengths.Nonempty)
    (hlower : ∀ γ : X.deckGroup, γ ≠ 1 → ∀ z : ℍ, L ≤ dist z (γ • z)) :
    L ≤ X.systole := by
  rw [systole]
  apply le_csInf hnonempty
  rintro length ⟨γ, hgamma, z, hlength⟩
  rw [hlength]
  exact hlower γ hgamma z

end UnmarkedQuotient

theorem UnmarkedQuotient.countable {g : ℕ} (X : UnmarkedQuotient g) : Countable X.deckGroup :=
  by
    let f (n : ℕ) := {γ : X.deckGroup | dist (I:ℍ) (γ • (I:ℍ)) ≤ n}
    have hf (n : ℕ) : (f n).Finite := by
      apply (finite_disjoint_inter_image (Γ := X.deckGroup) (K := ({I} : Set ℍ))
        (L := Metric.closedBall I n) isCompact_singleton (isCompact_closedBall I n)).subset
      intro γ hγ
      exact ⟨γ • I, ⟨⟨I,Set.mem_singleton I,rfl⟩,
        Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le hγ)⟩⟩
    apply Set.countable_univ_iff.mp
    refine (Set.countable_iUnion fun n => (hf n).countable).mono ?_
    intro γ _
    obtain ⟨n,h⟩ := exists_nat_gt (dist (I:ℍ) (γ • (I:ℍ)))
    exact Set.mem_iUnion.mpr ⟨n,h.le⟩

end SystolicGrowth
