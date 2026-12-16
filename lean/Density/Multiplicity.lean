import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

open MeasureTheory Finset Module Matrix
open scoped ENNReal Pointwise
namespace Density.Lattice

variable {ι : Type} [Fintype ι]

/-- A countable union with multiplicity at most M on the fundamental cell.
The estimate on finite families is enough even for infinite groups. -/
theorem multiplicity {G : Type} [AddGroup G] [Countable G]
    [AddAction G (ι → ℝ)] [MeasurableConstVAdd G (ι → ℝ)]
    [VAddInvariantMeasure G (ι → ℝ) volume] {F S : Set (ι → ℝ)}
    (hf : IsAddFundamentalDomain G F volume) (hs : MeasurableSet S)
    (M : ℝ≥0∞) (hM : ∀ (x : ι → ℝ) (t : Finset G), (∀ g ∈ t, x ∈ g +ᵥ S) →
      (t.card:ℝ≥0∞) ≤ M) :
    volume S ≤ M * volume F := by
  classical
  let f (g : G) := (g +ᵥ S).indicator (fun _ => (1:ℝ≥0∞))
  have h (g : G) : Measurable (f g) := measurable_const.indicator (hs.const_vadd g)
  have hle (x : ι → ℝ) : ∑' g, f g x ≤ M := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro t
    let u := t.filter (fun g => x ∈ g +ᵥ S)
    have he : ∑ g ∈ t, f g x = ∑ _g ∈ u, (1:ℝ≥0∞) := by
      rw [show u = _ from rfl, Finset.sum_filter]
      exact sum_congr rfl fun _ _ => Set.indicator_apply _ _ _
    rw [he,sum_const,nsmul_eq_mul,mul_one]
    exact hM x u fun _ hg => (mem_filter.mp hg).2
  have hint (g : G) : ∫⁻ x in F, f g x = volume ((g +ᵥ S) ∩ F) := by
    rw [show f g = _ from rfl,lintegral_indicator (hs.const_vadd g),setLIntegral_one,
      Measure.restrict_apply (hs.const_vadd g)]
  rw [hf.measure_eq_tsum S]
  simp_rw [← hint]
  rw [← lintegral_tsum (fun g => (h g).aemeasurable)]
  exact (lintegral_mono (fun x => hle x)).trans_eq (by rw [setLIntegral_const])

variable [DecidableEq ι]

noncomputable def columnBasis (A : Matrix ι ι ℝ) (h : A.det ≠ 0) : Basis ι ℝ (ι → ℝ) :=
  (Pi.basisFun ℝ ι).map (A.toLinearEquiv' (A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr h)))

theorem columns (A : Matrix ι ι ℝ) (h : A.det ≠ 0) (j : ι) : columnBasis A h j = A.col j := by
  rw [columnBasis, Basis.map_apply, Pi.basisFun_apply]
  exact Matrix.mulVec_single_one A j

theorem vol_columns (A : Matrix ι ι ℝ) (h : A.det ≠ 0) :
    volume (ZSpan.fundamentalDomain (columnBasis A h)) = ENNReal.ofReal |A.det| := by
  rw [ZSpan.volume_fundamentalDomain, show Matrix.of (columnBasis A h) = Aᵀ by
    ext i j
    exact congrFun (columns A h i) j, Matrix.det_transpose]

theorem column_span (A : Matrix ι ι ℝ) (h : A.det ≠ 0)
    (y : Submodule.span ℤ (Set.range (columnBasis A h))) :
    ∃ z : ι → ℤ, A *ᵥ (fun i => (z i:ℝ)) = y.val := by
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp y.property
  refine ⟨z,?_⟩
  rw [← hz]
  ext i
  simp [Matrix.mulVec,dotProduct,Finset.sum_apply,columns,zsmul_eq_mul,mul_comm]

end Density.Lattice
