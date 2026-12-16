import EveryGenus37.ConformalCharts
import EveryGenus37.ConformalCurves

/-! Assemble the smoothed coefficients on actual disk and branch charts.
Regularization happens strictly inside the parts not used by other charts. -/
open Metric Set Filter Real
open scoped ContDiff Topology
noncomputable section
namespace EveryGenus37.Conformal.Charts

variable {M ι : Type} [TopologicalSpace M] (C : Charts M ι)

def weight (i : ι) := coefficient (C.order i) (C.radius i)

theorem radius_lt (i : ι) {z : ℂ} (hz : z ∈ (C.chart i).target) :
    ‖z‖ < C.radius i := by
  simpa only [C.target, mem_ball, dist_zero_right] using hz

theorem unit_lt (i : ι) {z : ℂ} (hz : z ∈ (C.chart i).target) :
    ‖z‖ < 1 := (C.radius_lt i hz).trans (C.small i).2

theorem density_continuous (i : ι) :
    ContinuousOn (density (C.order i)) (C.chart i).target := by
  intro z hz
  have hu := C.unit_lt i hz
  by_cases hi : C.order i = 1
  · rw [show density (C.order i) = diskDensity from funext fun _ => ite_eq_left hi]
    exact (disk_smooth hu).continuousAt.continuousWithinAt
  · have hn : 1 - ‖z‖ ^ 4 ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hu (by decide))).ne'
    rw [show density (C.order i) = coneDensity from funext fun _ => ite_eq_right hi]
    exact (show ContinuousAt coneDensity z by unfold coneDensity; fun_prop (disch := assumption)).continuousWithinAt

theorem density_nonneg (i : ι) (z : ℂ) (hz : z ∈ (C.chart i).target) :
    0 ≤ density (C.order i) z := by
  have hu := C.unit_lt i hz
  unfold density
  split
  · exact (disk_pos hu).le
  · exact div_nonneg (by positivity)
      (sub_nonneg.mpr (pow_lt_one₀ (norm_nonneg _) hu (by decide)).le)

theorem outer (i j : ι) (hij : i ≠ j) {z : ℂ}
    (hz : z ∈ ((C.chart i).symm.trans (C.chart j)).source) :
    C.weight i z = density (C.order i) z ∧
    Laplacian.laplacian (fun w => log (C.weight i w)) z = C.weight i z ^ 2 :=
  coefficient_outer (C.orders i) (C.small i).1 (C.unit_lt i hz.1) (C.away i j hij _ hz)

theorem weight_change (i j : ι) (z : ℂ)
    (hz : z ∈ ((C.chart i).symm.trans (C.chart j)).source) :
    let g := (C.chart i).symm.trans (C.chart j)
    DifferentiableAt ℂ g z ∧ ‖deriv g z‖ * C.weight j (g z) = C.weight i z := by
  by_cases hij : i = j
  · subst j
    intro g
    have he : (g : ℂ → ℂ) =ᶠ[𝓝 z] id := by
      filter_upwards [(C.chart i).open_target.mem_nhds hz.1] with w hw
      exact (C.chart i).right_inv hw
    have hd := (hasDerivAt_id z).congr_of_eventuallyEq he
    exact ⟨hd.differentiableAt, by rw [hd.deriv, norm_one, one_mul]; exact congrArg _ he.eq_of_nhds⟩
  intro g
  have hy : g z ∈ ((C.chart j).symm.trans (C.chart i)).source := g.map_source hz
  rw [(C.outer i j hij hz).1, (C.outer j i (Ne.symm hij) hy).1]
  exact C.transition i j hij z hz

def atlas : Atlas M ι where
  chart := C.chart
  cover := C.cover
  coefficient := C.weight
  smooth i _ hz := (coefficient_smooth _ _ (C.unit_lt i hz)).contDiffWithinAt
  pos i _ hz := coefficient_pos _ _ (C.unit_lt i hz)
  change := C.weight_change

def localK (i : ι) (z : ℂ) :=
  -(Laplacian.laplacian (fun w => log (C.weight i w)) z / C.weight i z ^ 2)

def curvature (x : M) :=
  let i := Classical.choose (C.cover x)
  C.localK i (C.chart i x)

theorem localK_outer (i j : ι) (hij : i ≠ j) {z : ℂ}
    (hz : z ∈ ((C.chart i).symm.trans (C.chart j)).source) :
    C.localK i z = -1 := by
  have hp : 0 < C.weight i z := C.atlas.pos i z hz.1
  rw [localK, (C.outer i j hij hz).2, div_self (pow_ne_zero _ hp.ne')]

theorem curvature_chart (i : ι) {x : M} (hx : x ∈ (C.chart i).source) :
    C.curvature x = C.localK i (C.chart i x) := by
  let j := Classical.choose (C.cover x)
  have hj : x ∈ (C.chart j).source := Classical.choose_spec (C.cover x)
  change C.localK j (C.chart j x) = _
  by_cases hij : i = j
  · rw [hij]
  have hi' : C.chart i x ∈ ((C.chart i).symm.trans (C.chart j)).source := by
    refine ⟨(C.chart i).map_source hx, ?_⟩
    change (C.chart i).symm (C.chart i x) ∈ (C.chart j).source
    rwa [(C.chart i).left_inv hx]
  have hj' : C.chart j x ∈ ((C.chart j).symm.trans (C.chart i)).source := by
    refine ⟨(C.chart j).map_source hj, ?_⟩
    change (C.chart j).symm (C.chart j x) ∈ (C.chart i).source
    rwa [(C.chart j).left_inv hj]
  rw [C.localK_outer i j hij hi', C.localK_outer j i (Ne.symm hij) hj']

theorem curvature_le (x : M) : C.curvature x ≤ -1 := by
  obtain ⟨i,hx⟩ := C.cover x
  have hz := (C.chart i).map_source hx
  have hp : 0 < C.weight i (C.chart i x) := C.atlas.pos i _ hz
  rw [C.curvature_chart i hx, localK, neg_le_neg_iff, le_div_iff₀ (sq_pos_of_pos hp), one_mul]
  exact coefficient_laplace _ (C.small i).1 (C.small i).2 (C.unit_lt i hz)

theorem curvature_laplace (i : ι) (z : ℂ) (hz : z ∈ (C.chart i).target) :
    Laplacian.laplacian (fun w => log (C.weight i w)) z =
      -(C.weight i z ^ 2 * C.curvature ((C.chart i).symm z)) := by
  have hp : 0 < C.weight i z := C.atlas.pos i z hz
  rw [C.curvature_chart i ((C.chart i).map_target hz), (C.chart i).right_inv hz,
    localK, mul_neg, neg_neg, mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

end EveryGenus37.Conformal.Charts
