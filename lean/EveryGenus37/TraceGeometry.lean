import EveryGenus37.TraceSplit
import Density.Geometry

/-! Specialization to the marked upper half-plane metric used in the target. -/

namespace EveryGenus37.Trace

open NumberField
open scoped MatrixGroups UpperHalfPlane

theorem trace_exponential {z d L : ℝ} (hd : 0 < d) (hL : L ≤ 4 * Real.log d)
    (hz : 2 * d ^ 2 < |z|) : 2 * Real.exp (L / 2) < |z| := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) hz
  calc
    Real.exp (L / 2) ≤ Real.exp (Real.log d + Real.log d) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = d ^ 2 := by rw [Real.exp_add, Real.exp_log hd, sq]

/-- For every base point, the displacement of the represented matrix is
strictly larger than the common target L. -/
theorem split_displacement
    {F K : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [IsTotallyReal K] [Algebra F K] [FiniteDimensional F K]
    (σ₀ : K →+* ℂ) {t : 𝓞 F} {z d : K}
    (ht : (t : F) = Algebra.trace F K ((z - 2) / d ^ 2))
    {S : Type*} [CommRing S] (φ : 𝓞 F →+* S) (hφ : φ t = 0)
    {p : ℕ} [CharP S p] (hp : 6 < p)
    (hf : 40 ≤ Module.finrank ℚ F)
    (hz : ∀ σ : K →+* ℂ, σ ≠ σ₀ → -2 < atReal σ z ∧ atReal σ z < 2)
    (hd : ∀ σ : K →+* ℂ, σ ≠ σ₀ → 4 * (Module.finrank F K : ℝ) ≤ 3 * atReal σ d ^ 2)
    (hd₀ : 2 ≤ atReal σ₀ d) {L : ℝ} (hL : L ≤ 4 * Real.log (atReal σ₀ d))
    (γ : SL(2, ℝ)) (hγ : Density.realTrace γ = atReal σ₀ z) (x : ℍ) :
    L < dist x (γ • x) := by
  apply Density.displacement_of_trace
  rw [hγ]
  exact trace_exponential (by linarith : 0 < atReal σ₀ d) hL
    (split_trace σ₀ ht φ hφ hp hf hz hd (by nlinarith))

end EveryGenus37.Trace
