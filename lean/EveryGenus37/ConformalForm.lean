import EveryGenus37.ConformalAtlas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The indexed atlas supplies the actual smooth charted space. Its
coordinate quadratic forms pull back identically on every overlap. -/
open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace EveryGenus37.Conformal.Atlas

variable {M ι : Type} [TopologicalSpace M] (A : Atlas M ι)

def index (x : M) : ι := Classical.choose (A.cover x)

theorem index_mem (x : M) : x ∈ (A.chart (A.index x)).source :=
  Classical.choose_spec (A.cover x)

@[instance_reducible] def charted : ChartedSpace ℂ M where
  atlas := Set.range A.chart
  chartAt := fun x => A.chart (A.index x)
  mem_chart_source := A.index_mem
  chart_mem_atlas := fun _ => mem_range_self _

theorem transition_smooth (i j : ι) :
    ContDiffOn ℝ ∞ ((A.chart i).symm.trans (A.chart j))
      ((A.chart i).symm.trans (A.chart j)).source := by
  have h : DifferentiableOn ℂ ((A.chart i).symm.trans (A.chart j))
      ((A.chart i).symm.trans (A.chart j)).source :=
    fun z hz => (A.change i j z hz).1.differentiableWithinAt
  exact (h.contDiffOn (n := ∞) (OpenPartialHomeomorph.open_source _)).restrict_scalars ℝ

theorem manifold : letI := A.charted; IsManifold 𝓘(ℝ, ℂ) ∞ M := by
  let _ := A.charted
  apply isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ M
  rintro e e' ⟨i,rfl⟩ ⟨j,rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, Set.range_id, inter_univ] using A.transition_smooth i j

def form (i : ι) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (A.coefficient i z ^ 2) • innerSL ℝ

theorem form_apply (i : ι) (z v u : ℂ) :
    A.form i z v u = A.coefficient i z ^ 2 * (v.re * u.re + v.im * u.im) := by
  change A.coefficient i z ^ 2 * inner ℝ v u = _
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem form_self (i : ι) (z v : ℂ) :
    A.form i z v v = (A.coefficient i z * ‖v‖)^2 := by
  change A.coefficient i z ^ 2 * inner ℝ v v = _
  rw [real_inner_self_eq_norm_sq, mul_pow]

theorem form_pos (i : ι) {z : ℂ} (hz : z ∈ (A.chart i).target) (v : ℂ) (hv : v ≠ 0) :
    0 < A.form i z v v := by
  rw [A.form_self]
  exact sq_pos_of_pos (mul_pos (A.pos i z hz) (norm_pos_iff.mpr hv))

theorem form_bounded (i : ι) {z : ℂ} (hz : z ∈ (A.chart i).target) :
    Bornology.IsVonNBounded ℝ {v : ℂ | A.form i z v v < 1} := by
  refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨1 / A.coefficient i z, fun v hv => ?_⟩
  rw [le_div_iff₀ (A.pos i z hz), mul_comm]
  change A.form i z v v < 1 at hv
  rw [A.form_self] at hv
  nlinarith

theorem form_smooth (i : ι) {z : ℂ} (hz : z ∈ (A.chart i).target) :
    ContDiffAt ℝ ∞ (A.form i) z := by
  let _ : IsBoundedSMul ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) _ _
      (inferInstanceAs (NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)))
  exact (((A.smooth i).contDiffAt ((A.chart i).open_target.mem_nhds hz)).pow 2).smul contDiffAt_const

theorem form_pullback (i j : ι) {z : ℂ}
    (hz : z ∈ ((A.chart i).symm.trans (A.chart j)).source) (v u : ℂ) :
    let g := (A.chart i).symm.trans (A.chart j)
    A.form j (g z) (fderiv ℝ g z v) (fderiv ℝ g z u) = A.form i z v u := by
  intro g
  obtain ⟨hd, he⟩ := A.change i j z hz
  have h (x : ℂ) : fderiv ℝ g z x = x * deriv g z := by
    rw [(hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  rw [h, h, A.form_apply, A.form_apply, ← he, mul_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

end EveryGenus37.Conformal.Atlas
