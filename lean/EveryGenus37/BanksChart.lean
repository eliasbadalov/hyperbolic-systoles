import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-! Two chart constructions used both at the regular seams and at the
branch points. Local openness follows from covering a neighborhood and
the compact closed disk, without an appeal to invariance of domain. -/

open Set Metric Topology
open scoped Classical
noncomputable section
namespace EveryGenus37.Banks

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem glue_two {S T : Set X} (hS : IsClosed S) (hT : IsClosed T) (hST : S ∪ T = univ)
    (left : C(S,Y)) (right : C(T,Y))
    (h : ∀ x (u : x ∈ S) (v : x ∈ T), left ⟨x,u⟩ = right ⟨x,v⟩) :
    ∃ f : C(X,Y), (∀ x : S, f x = left x) ∧ (∀ y : T, f y = right y) := by
  have hcov (x : X) (u : x ∉ S) : x ∈ T := by
    have hx : x ∈ S ∪ T := hST.symm ▸ mem_univ x
    exact hx.resolve_left u
  let f := fun x => if u : x ∈ S then left ⟨x,u⟩ else right ⟨x,hcov x u⟩
  have hl (x : S) : f x = left x := dite_eq_left x.property
  have hr (y : T) : f y = right y := by
    by_cases u : y.val ∈ S
    · exact (dite_eq_left u).trans (h y.val u y.prop)
    · exact dite_eq_right u
  have hc : Continuous f := by
    have hs : ContinuousOn f S := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact left.continuous.congr (fun x => (hl x).symm)
    have ht : ContinuousOn f T := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact right.continuous.congr (fun x => (hr x).symm)
    have hu := hs.union_of_isClosed ht hS hT
    rwa [hST, continuousOn_univ] at hu
  exact ⟨⟨f,hc⟩,hl,hr⟩

abbrev Disc (R : ℝ) := ↥(closedBall (0 : ℂ) R)

def origin {R : ℝ} (hR : 0 < R) : Disc R := ⟨0,mem_closedBall_self hR.le⟩

theorem chart_of_disc [T2Space X] {R : ℝ} (hR : 0 < R)
    (f : C(Disc R,X)) (hi : Function.Injective f)
    (ho : range f ∈ nhds (f (origin hR))) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (r : ℝ), 0 < r ∧ r < R ∧
      e.target = ball 0 r ∧ (∀ z : Disc R, ‖z.val‖ < r → e.symm z.val = f z) ∧
      f (origin hR) ∈ e.source ∧ e (f (origin hR)) = 0 := by
  let : CompactSpace (Disc R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : Nonempty (Disc R) := ⟨origin hR⟩
  have hf := f.continuous.isClosedEmbedding hi
  let g := Function.invFun f
  have hgf (z : Disc R) : g (f z) = z := Function.leftInverse_invFun hi z
  have hfg : EqOn (f ∘ g) id (range f) := by
    rintro _ ⟨z,rfl⟩
    exact congrArg f (hgf z)
  have hg : ContinuousOn g (range f) :=
    hf.isInducing.continuousOn_iff.mpr (continuousOn_id.congr hfg)
  have hz : f ⁻¹' interior (range f) ∈ nhds (origin hR) :=
    f.continuous.continuousAt (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ho))
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hz
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR hδ)
  have hrR : r < R := hr'.trans_le (min_le_left _ _)
  let V := {z : Disc R | ‖z.val‖ < r}
  let U := f '' V
  have hU : IsOpen U := by
    have he : U = interior (range f) \ (f '' Vᶜ) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        refine ⟨hs ?_, ?_⟩
        · change dist z.val (0 : ℂ) < δ
          rw [dist_zero_right]
          exact lt_trans hz (hr'.trans_le (min_le_right _ _))
        · rintro ⟨y,hy,hyz⟩
          exact hy ((hi hyz).symm ▸ hz)
      · rintro ⟨hx,hx'⟩
        obtain ⟨z,rfl⟩ := interior_subset hx
        exact ⟨z,Classical.byContradiction fun h => hx' ⟨z,h,rfl⟩,rfl⟩
    have hv : IsOpen V := isOpen_lt continuous_subtype_val.norm continuous_const
    rw [he]
    exact isOpen_interior.sdiff (hf.isClosedMap _ hv.isClosed_compl)
  let j := fun z : ℂ => if h : z ∈ closedBall (0 : ℂ) R then (⟨z,h⟩ : Disc R) else origin hR
  have hj (z : Disc R) : j z.val = z := dite_eq_left z.prop
  have hj' (z : ℂ) (h : z ∈ ball (0 : ℂ) r) : (j z).val = z :=
    congrArg Subtype.val (hj ⟨z,ball_subset_closedBall (ball_subset_ball hrR.le h)⟩)
  have hc : ContinuousOn j (ball 0 r) :=
    IsInducing.subtypeVal.continuousOn_iff.mpr (continuousOn_id.congr (fun z hz => hj' z hz))
  let e : OpenPartialHomeomorph X ℂ := {
    toFun := fun x => (g x).val
    invFun := fun z => f (j z)
    source := U
    target := ball 0 r
    map_source' := by
      rintro _ ⟨z,hz,rfl⟩
      rw [hgf,mem_ball,dist_zero_right]
      exact hz
    map_target' := fun z h => ⟨j z,by
      change ‖(j z).val‖ < r
      rw [hj' z h]
      simpa only [mem_ball,dist_zero_right] using h,rfl⟩
    left_inv' := by
      rintro _ ⟨z,_,rfl⟩
      rw [hgf,hj]
    right_inv' := by
      intro z h
      rw [hgf,hj' z h]
    open_source := hU
    open_target := isOpen_ball
    continuousOn_toFun := continuous_subtype_val.comp_continuousOn (hg.mono (image_subset_range _ _))
    continuousOn_invFun := f.continuous.comp_continuousOn hc }
  refine ⟨e,r,hr,hrR,rfl,fun z _ => congrArg f (hj z),?_,?_⟩
  · exact ⟨origin hR,by change ‖(0:ℂ)‖ < r; rwa [norm_zero],rfl⟩
  · exact congrArg Subtype.val (hgf (origin hR))

end EveryGenus37.Banks
