import Mathlib.Analysis.Fourier.AddCircleMulti

open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Density.Box

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

abbrev haar (ι : Type) [Fintype ι] := (volume : Measure (UnitAddTorus ι))

theorem orthogonal (m n : ι → ℤ) :
    (∫ z, mFourier n z * conj (mFourier m z) ∂haar ι) = if m = n then 1 else 0 := by
  simpa only [mFourierLp, ContinuousMap.inner_toLp] using!
    (orthonormal_iff_ite.mp orthonormal_mFourier) m n

theorem haar_char {n : ι → ℤ} (h : n ≠ 0) :
    (∫ z, mFourier n z ∂haar ι) = 0 := by
  simpa [mFourier_zero,Ne.symm h] using orthogonal 0 n

theorem int_poly (μ : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ]
    (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) :
    (∫ z, (∑ i ∈ s, c i • mFourier i) z ∂μ) =
    ∑ i ∈ s, c i * ∫ z, mFourier i z ∂μ := by
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun i _ => integral_const_mul _ _
  · exact fun i _ => (continuous_const.mul (mFourier i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem coefficient_bound (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) {m : ι → ℤ}
    (hm : m ∈ s) :
    ‖c m‖ ≤ ∫ z, ‖(∑ i ∈ s, c i • mFourier i) z‖ ∂haar ι := by
  let f := ∑ i ∈ s, c i • mFourier i
  have he : (∫ z, f z * conj (mFourier m z) ∂haar ι) = c m := by
    simp only [f, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, sum_mul,
      mul_assoc]
    rw [integral_finsetSum]
    · simp [integral_const_mul, orthogonal,hm]
    · intro i _
      exact (show Continuous fun z => c i * (mFourier i z * conj (mFourier m z)) by
        fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := norm_integral_le_integral_norm (μ := haar ι) (fun z => f z * conj (mFourier m z))
  rw [he] at h
  refine h.trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)))
  have hnorm : ‖mFourier m z‖ = 1 := by
    simp [mFourier, norm_prod]
  change ‖f z * conj (mFourier m z)‖ = ‖f z‖
  rw [norm_mul, Complex.norm_conj, hnorm, mul_one]

def moment (μ : Measure (UnitAddTorus ι)) (i : ι → ℤ) := ∫ z, mFourier i z ∂μ

/-- The hypothesis only tests finite frequency sets off zero. -/
def OffZero (μ : Measure (UnitAddTorus ι)) (K : ℝ) : Prop :=
  ∀ s : Finset (ι → ℤ), (0 : ι → ℤ) ∉ s → ∑ i ∈ s, ‖moment μ i‖ ≤ K

theorem poly_bound {μ : Measure (UnitAddTorus ι)} [IsProbabilityMeasure μ] {K : ℝ}
    (h : OffZero μ K) (f : C(UnitAddTorus ι,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    ‖(∫ z, f z ∂μ) - ∫ z, f z ∂haar ι‖ ≤ K * ∫ z, ‖f z‖ ∂haar ι := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let s := c.support
  let B := ∫ z, ‖(∑ i ∈ s, c i • mFourier i) z‖ ∂haar ι
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  unfold Finsupp.sum
  rw [int_poly, int_poly, ← sum_sub_distrib]
  have ht : (∑ i ∈ s, (c i * (∫ z, mFourier i z ∂μ) - c i * ∫ z, mFourier i z ∂haar ι)) =
      ∑ i ∈ s.erase 0, c i * moment μ i := by
    have he : c 0 * (∫ z, mFourier 0 z ∂μ) - c 0 * (∫ z, mFourier 0 z ∂haar ι) = 0 := by
      simp [mFourier_zero]
    let δ (i : ι → ℤ) := c i * (∫ z, mFourier i z ∂μ) - c i * (∫ z, mFourier i z ∂haar ι)
    have heq : ∑ i ∈ s.erase 0, δ i = ∑ i ∈ s, δ i := by
      apply sum_subset (erase_subset _ _)
      intro i hi hni
      obtain rfl : i = 0 := Classical.byContradiction fun h => hni (mem_erase.mpr ⟨h,hi⟩)
      exact he
    apply heq.symm.trans
    refine sum_congr rfl fun i hi => ?_
    unfold δ
    rw [haar_char (mem_erase.mp hi).1,mul_zero,sub_zero]
    rfl
  rw [ht]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ s.erase 0, ‖moment μ i‖ * B := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (coefficient_bound s c (mem_erase.mp hi).2) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h _ (notMem_erase _ _)) hB

end Density.Box
