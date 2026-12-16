import EveryGenus37.UniformFrame

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
Adapted from SystolicGrowth through Transfer.Sew.GluingConformalCurvaturePDE.
The local coefficient is arbitrary and the background curvature is
computed in a conformal chart of the chosen atlas.
-/
open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped Manifold Topology ContDiff
noncomputable section
namespace EveryGenus37.Background
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

local instance : NeZero (Module.finrank ℝ ℂ) := ⟨by simp [Complex.finrank_real_complex]⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M]

/-- **Math.** The logarithmic Laplace formula for the initial metric in the
chosen chart at each point. -/
def Canonical (P : Background M) : Prop :=
  ∀ b : M, let Q := P.patch b
    Q.chart = chartAt ℂ b ∧
    Laplacian.laplacian (fun z => Real.log (Q.coefficient z)) (Q.chart b) =
      -(Q.coefficient (Q.chart b) ^ 2 * P.K b)

private theorem exp_add_log (v r : ℝ) (hr : 0 < r) :
    Real.exp (2 * (v + Real.log r)) = Real.exp (2 * v) * r ^ 2 := by
  rw [show 2 * (v + Real.log r) = 2 * v + (Real.log r + Real.log r) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hr, pow_two]

variable [T2Space M] [CompactSpace M]

theorem curvature (P : Background M) (hP : P.Canonical)
    (u : M → ℝ) (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ u) (b : M)
    (hpde : let Q := P.patch b
      Laplacian.laplacian (u ∘ Q.chart.symm) (Q.chart b) =
        Q.coefficient (Q.chart b) ^ 2 * (P.K b + Real.exp (2 * u b))) :
    let g := conformalRiemannianMetric P.metric u hu
    ∀ x y : TangentSpace 𝓘(ℝ, ℂ) b,
      g.metricInner b x x * g.metricInner b y y - (g.metricInner b x y) ^ 2 =
        g.metricInner b (g.leviCivitaConnection.curvatureOperatorAt b x y y) x := by
  let I := modelWithCornersSelf ℝ ℂ
  let e := extChartAt I b
  let z := e b
  let Q := P.patch b
  let g := conformalRiemannianMetric P.metric u hu
  let v : ℂ → ℝ := u ∘ e.symm
  let l : ℂ → ℝ := fun t => Real.log (Q.coefficient t)
  let f : ℂ → ℝ := v + l
  have hc : Q.chart = chartAt ℂ b := (hP b).1
  have hz : z ∈ e.target := mem_extChartAt_target b
  have hpoint : e.symm z = b := extChartAt_to_inv b
  have he : (e : M → ℂ) = Q.chart := by
    simp only [hc, e, extChartAt_coe, I, modelWithCornersSelf_coe, Function.id_comp]
  have hinv : (e.symm : ℂ → M) = Q.chart.symm := by
    simp only [hc, e, extChartAt_coe_symm, I, modelWithCornersSelf_coe_symm, Function.comp_id]
  have ht : e.target = Q.chart.target := by simp [hc,e,extChartAt,I]
  have hpos (q : ℂ) (hq : q ∈ e.target) : 0 < Q.coefficient q :=
    Q.coefficient_pos _ (by rwa [← ht])
  have hv : ContDiffOn ℝ ∞ v e.target :=
    (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm b)).contDiffOn
  have hl : ContDiffOn ℝ ∞ l e.target :=
    (show ContDiffOn ℝ ∞ Q.coefficient e.target by rw [ht]; exact Q.coefficient_smooth).log
      (fun q hq => (hpos q hq).ne')
  have hn : ∀ᶠ q in 𝓝 z, e.symm q ∈ Q.region := by
    rw [hinv]
    have hm := Q.region_open.mem_nhds (show b ∈ Q.region from P.mem b)
    have hcont := Q.chart.symm.continuousAt (show z ∈ Q.chart.target by rwa [← ht])
    exact hcont.preimage_mem_nhds (by rw [← hinv,hpoint]; exact hm)
  have hm : ∀ᶠ q in 𝓝 z, ∀ a d,
      chartMetricInner g b q a d = Real.exp (2*f q) * (a.re*d.re+a.im*d.im) := by
    filter_upwards [hn,(isOpen_extChartAt_target b).mem_nhds hz] with q hq hq'
    intro a d
    have htens := Q.canonical_tensor b hc (e.symm q) hq a d
    rw [← he,e.right_inv hq'] at htens
    rw [conformalRiemannianMetric_chartMetricInner, htens,
      show f q = v q + Real.log (Q.coefficient q) from rfl, exp_add_log _ _ (hpos q hq')]
    exact (mul_assoc _ _ _).symm
  have hvz : v z = u b := by simp only [v,Function.comp_apply,hpoint]
  have htwo : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hv' : Laplacian.laplacian v z =
      Q.coefficient z ^ 2 * (P.K b + Real.exp (2*u b)) := by
    simpa only [v,z,hinv,he] using hpde
  have hl' : Laplacian.laplacian l z = -(Q.coefficient z ^ 2 * P.K b) := by
    rw [show z = Q.chart b from congrFun he b]
    exact (hP b).2
  have hnz : e.target ∈ 𝓝 z := (isOpen_extChartAt_target b).mem_nhds hz
  have hlap : Laplacian.laplacian f z = Real.exp (2*f z) := by
    rw [(hv.contDiffAt hnz).of_le htwo |>.laplacian_add ((hl.contDiffAt hnz).of_le htwo),
      hv',hl',show f z = v z + Real.log (Q.coefficient z) from rfl,exp_add_log _ _ (hpos z hz),hvz]
    ring
  have h := conformalEuclideanMetric_curvatureOperatorAt_eq_of_laplacian g b f
    (hv.add hl) hz hm hlap
  rw [hpoint] at h
  exact h

end EveryGenus37.Background
