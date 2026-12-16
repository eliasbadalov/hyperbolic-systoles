import EveryGenus37.UniformCurvature
import EveryGenus37.UniformSolve
import EveryGenus37.UniformSpeed
import EveryGenus37.DevelopModel
import Mathlib.Analysis.Convex.Contractible

open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped Manifold Topology ContDiff UpperHalfPlane
noncomputable section
namespace EveryGenus37
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

theorem surface_semilocal (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] :
    TauCeti.SemilocallySimplyConnectedSpace M := by
  apply TauCeti.SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds_isSimplyConnected
  intro b
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hb))
  let B := Metric.ball (e b) r
  have hB : ContractibleSpace B := (convex_ball (e b) r).contractibleSpace
    ⟨e b,Metric.mem_ball_self hr⟩
  have hU : ContractibleSpace (e.symm '' B) :=
    (e.symm.homeomorphOfImageSubsetSource hs rfl).symm.contractibleSpace
  refine ⟨e.symm '' B,?_,inferInstanceAs (SimplyConnectedSpace (e.symm '' B))⟩
  rw [e.symm_image_eq_source_inter_preimage hs]
  exact inter_mem (e.open_source.mem_nhds hb) (e.continuousAt hb (Metric.ball_mem_nhds _ hr))

variable [IsManifold 𝓘(ℝ, ℂ) ∞ M] [ConnectedSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

namespace Background
open Develop

/-- **Math.** The original marked manifold admits a smooth universal
covering by the Poincaré plane. Its pullback metric identity and the
total conformal area use exactly the same function on the original base. -/
theorem uniform_cover (P : Background M) (hP : P.Canonical) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ u ∧ (∀ x, 0 ≤ u x) ∧
      (∫ x, Real.exp (2*u x) ∂P.area) = -(∫ x, P.K x ∂P.area) ∧
      ∃ F : ℍ → M, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F ∧ IsCoveringMap F ∧
        Function.Surjective F ∧ P.PullsBack u F := by
  obtain ⟨u,hu,hpos,hm,hpde⟩ := P.solve
  obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ _
  let := surface_semilocal M
  let g := conformalRiemannianMetric P.metric u hu
  let := cover_sigma x g
  have hK := fun b => P.curvature hP u hu b (hpde (P.patch b) b (P.mem b))
  let Φ := developing x g hK
  have hiso := developing_isIsometry x g hK
  let F : ℍ → M := projection x ∘ Φ.symm
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F :=
    (smoothProjection x).contMDiff.comp Φ.symm.contMDiff
  refine ⟨u,hu,hpos,hm,F,hc,(projection_isCoveringMap x).comp_homeomorph Φ.symm.toHomeomorph,
    (projection_surjective x).comp Φ.symm.surjective,?_⟩
  intro z v
  have he := mfderiv_comp_apply z
    ((smoothProjection x).contMDiff.mdifferentiable (by simp) (Φ.symm z))
    (Φ.symm.mdifferentiable (by simp) z) v
  have hπ := ((smoothProjection_isSmoothCoveringMap x).isRiemannianCovering_coveringMetric g).2
  change g.inner (smoothProjection x (Φ.symm z))
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (smoothProjection x ∘ Φ.symm) z v)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (smoothProjection x ∘ Φ.symm) z v) = _
  rw [he,hπ.inner_mfderiv,hiso.symm.inner_mfderiv,upperHalfPlanePoincareMetric_inner,
    real_inner_self_eq_norm_sq]

end Background
end EveryGenus37
