/- Adapted in part from SystolicGrowth, Geometry/ExerciseGeometryFoundation.lean
   under Apache-2.0. Use the actual graph vertex setoid, with no marking. -/
import Density.Poly.DirichletFanAngles
import Density.Poly.SurfaceBoundaryGraphEdgeAlphabet

open MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace SystolicGrowth

/-- A fixed-point-free involution on a finite linearly ordered type partitions
the elements into pairs.  The smaller member of each pair is a canonical
representative, so the total cardinality is twice the number of representatives. -/
theorem fin_card_eq_two_mul_representatives (n : ℕ)
    (f : Fin n → Fin n) (hinvol : Function.Involutive f)
    (hfixed : ∀ i, f i ≠ i) :
    n = 2 * Fintype.card {i : Fin n // i < f i} := by
  classical
  let lower : Fin n → Prop := fun i => i < f i
  let upper : Fin n → Prop := fun i => f i < i
  have hpartition (i : Fin n) : lower i ∨ upper i := by
    rcases lt_or_gt_of_ne (hfixed i) with h | h
    · exact Or.inr h
    · exact Or.inl h
  let e : {i : Fin n // lower i} ≃ {i : Fin n // upper i} := {
    toFun := fun i => ⟨f i.1, by
      change f (f i.1) < f i.1
      simpa only [hinvol i.1] using i.2⟩
    invFun := fun i => ⟨f i.1, by
      change f i.1 < f (f i.1)
      simpa only [hinvol i.1] using i.2⟩
    left_inv := fun i => Subtype.ext (hinvol i.1)
    right_inv := fun i => Subtype.ext (hinvol i.1) }
  have hEq : Fintype.card {i : Fin n // lower i} =
      Fintype.card {i : Fin n // upper i} := Fintype.card_congr e
  let ecomp : {i : Fin n // upper i} ≃ {i : Fin n // ¬ lower i} := {
    toFun := fun i => ⟨i.1, fun hilow => (lt_asymm hilow i.2)⟩
    invFun := fun i => ⟨i.1, by
      have hle : f i.1 ≤ i.1 := not_lt.mp i.2
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact False.elim (hfixed i.1 heq)⟩
    left_inv := fun i => Subtype.ext rfl
    right_inv := fun i => Subtype.ext rfl }
  have hComplement : Fintype.card {i : Fin n // upper i} =
      Fintype.card (Fin n) - Fintype.card {i : Fin n // lower i} := by
    rw [Fintype.card_congr ecomp]
    exact Fintype.card_subtype_compl lower
  have hle : Fintype.card {i : Fin n // lower i} ≤ Fintype.card (Fin n) :=
    Fintype.card_subtype_le lower
  rw [Fintype.card_fin] at hComplement hle
  rw [← hEq] at hComplement
  have hsub : n - Fintype.card {i : Fin n // lower i} =
      Fintype.card {i : Fin n // lower i} := hComplement.symm
  have hsum := (Nat.sub_eq_iff_eq_add' hle).mp hsub
  simpa [two_mul] using hsum

open Vendored.RiemannDynamics in
/-- The existing native orbit quotient counts precisely the imported actual
polygon vertex classes, via an explicit quotient-to-orbit-class bijection. -/
theorem intrinsicVertexOrbitCount_eq_polygonVertexClassCount
    {g : ℕ} {X : UnmarkedQuotient g} {o : ℍ}
    (B : DirichletBoundarySegments X o) :
    polygonVertexClassCount X.deckGroup o =
      Fintype.card (Quotient (B.intrinsicBoundaryGraphVertexSetoid)) := by
  classical
  have hvertices := B.range_intrinsicCyclicVertex_eq_polygonVertices
  let classOf : Fin B.intrinsicBoundaryRadialCuts.card →
      polygonVertexClasses X.deckGroup o := fun i =>
    ⟨MulAction.orbit X.deckGroup (B.intrinsicCyclicVertex i) ∩
      polygonVertices X.deckGroup o,
      ⟨B.intrinsicCyclicVertex i, hvertices ▸ Set.mem_range_self i, rfl⟩⟩
  have hclass : ∀ i j, B.intrinsicBoundaryGraphVertexSetoid i j → classOf i = classOf j := by
    intro i j hij
    apply Subtype.ext
    rw [B.intrinsicBoundaryGraphVertexSetoid_iff] at hij
    rcases hij with ⟨γ, hγ⟩
    dsimp [classOf]
    rw [← hγ, MulAction.orbit_smul]
  let f : Quotient (B.intrinsicBoundaryGraphVertexSetoid) →
      polygonVertexClasses X.deckGroup o := Quotient.lift classOf hclass
  have hinj : Function.Injective f := by
    intro a b hab
    induction a using Quotient.inductionOn with | h i =>
      induction b using Quotient.inductionOn with | h j =>
        apply Quotient.sound
        apply (B.intrinsicBoundaryGraphVertexSetoid_iff i j).mpr
        have heq : (classOf i).val = (classOf j).val := congrArg Subtype.val hab
        have hj : B.intrinsicCyclicVertex j ∈ (classOf j).val :=
          ⟨MulAction.mem_orbit_self _, hvertices ▸ Set.mem_range_self j⟩
        have hj' : B.intrinsicCyclicVertex j ∈ (classOf i).val := heq ▸ hj
        exact MulAction.mem_orbit_iff.mp hj'.1
  have hsurj : Function.Surjective f := by
    rintro ⟨C, v, hv, rfl⟩
    obtain ⟨i, rfl⟩ := hvertices.symm ▸ hv
    exact ⟨Quotient.mk _ i, rfl⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let : Fintype (polygonVertexClasses X.deckGroup o) :=
    Fintype.ofEquiv (Quotient (B.intrinsicBoundaryGraphVertexSetoid)) e
  exact (Set.ncard_eq_toFinset_card' _).trans
    ((Set.toFinset_card _).trans (Fintype.card_congr e).symm)

open Vendored.RiemannDynamics

variable {j : ℕ} {X : UnmarkedQuotient j} {o : ℍ}

theorem DirichletBoundarySegments.euler_count (B : DirichletBoundarySegments X o) :
    Fintype.card B.IntrinsicBoundaryNonTreeEdge + polygonVertexClassCount X.deckGroup o =
      polygonSideCount X.deckGroup o + 1 := by
  have hs := B.polygonSideCount_eq_intrinsicBoundarySideCount_half
  have hp : B.intrinsicBoundaryRadialCuts.card = 2 * Fintype.card B.IntrinsicBoundaryPhysicalEdge :=
    fin_card_eq_two_mul_representatives _ B.intrinsicCyclicPairing
      B.intrinsicCyclicPairing_involutive B.intrinsicCyclicPairing_ne_self
  have hv : polygonVertexClassCount X.deckGroup o = Fintype.card B.IntrinsicBoundaryGraphVertex :=
    intrinsicVertexOrbitCount_eq_polygonVertexClassCount B
  have he := B.intrinsicBoundaryNonTreeEdge_card_add_vertices
  omega

theorem DirichletBoundarySegments.area_of_rank (B : DirichletBoundarySegments X o)
    {g : ℕ} (hg : Fintype.card B.IntrinsicBoundaryNonTreeEdge = 2*g) :
    2 ≤ g ∧ (volume (dirichletDomain X.deckGroup o)).toReal = 4*Real.pi*((g:ℝ)-1) := by
  obtain ⟨R,hdense⟩ := X.exists_dirichlet_orbit_density_bound o
  have he := volume_dirichletDomain_gaussBonnet
    (inferInstance : ProperlyDiscontinuousSMul X.deckGroup ℍ)
    X.deck_fixing_point_acts_trivially (X.basepoint_mem_interior_dirichletDomain o) hdense
  have hnat := B.euler_count
  rw [hg] at hnat
  have hr : 2*(g:ℝ) + polygonVertexClassCount X.deckGroup o =
      (polygonSideCount X.deckGroup o:ℝ) + 1 := by exact_mod_cast hnat
  have ha : 2 * Real.pi * ((polygonSideCount X.deckGroup o:ℝ) - 1 -
      polygonVertexClassCount X.deckGroup o) = 4*Real.pi*((g:ℝ)-1) := by
    linear_combination -2*Real.pi * hr
  rw [ha] at he
  have hp : 0 < 4*Real.pi*((g:ℝ)-1) := by
    apply ENNReal.ofReal_pos.mp
    rw [← he,← X.covolume_eq_dirichletDomain_volume o]
    exact pos_iff_ne_zero.mpr X.covolume_ne_zero
  have hg' : (1:ℝ) < g := sub_pos.mp (pos_of_mul_pos_right hp (by positivity))
  refine ⟨?_,by rw [he,ENNReal.toReal_ofReal hp.le]⟩
  exact_mod_cast (show (1:ℝ) < g from hg')

end SystolicGrowth
