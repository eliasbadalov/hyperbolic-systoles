import Density.QPlaces
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField NNReal ENNReal Classical
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]

/-- Shrink all but one embedding into the open unit interval. -/
theorem small_others (σ : E →+* ℂ) :
    ∃ x : 𝓞 E, x ≠ 0 ∧ ‖σ x‖ < Real.sqrt (discr E).natAbs + 1 ∧
      ∀ τ : E →+* ℂ, τ ≠ σ → ‖τ x‖ < 1 := by
  let B := NNReal.sqrt ‖discr E‖₊ + 1
  let w := InfinitePlace.mk σ
  let f : InfinitePlace E → ℝ≥0 := fun z => if z = w then B else 1
  have hB : minkowskiBound E 1 < (convexBodyLTFactor E : ℝ≥0∞) * B := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one,one_mul,
      mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
      convexBodyLTFactor, IsTotallyReal.nrComplexPlaces_eq_zero,
      ← IsTotallyReal.finrank, pow_zero, one_mul, pow_zero, mul_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat,mul_comm]
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ENNReal.coe_lt_coe]
    exact mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
  have hv : minkowskiBound E 1 < MeasureTheory.volume (convexBodyLT E f) := by
    rw [convexBodyLT_volume]
    simp only [f,(IsTotallyReal.isReal _).mult_eq_one,pow_one,Finset.prod_ite_eq',
      Finset.mem_univ,ite_true]
    exact hB
  obtain ⟨x,hx,h⟩ := exists_ne_zero_mem_ringOfIntegers_lt E hv
  refine ⟨x,hx,?_,?_⟩
  · have hz := h w
    rw [show f w = B from ite_eq_left rfl] at hz
    change ‖σ x‖ < (B:ℝ) at hz
    simpa [B, Int.norm_eq_abs] using hz
  intro τ hτ
  have hn : InfinitePlace.mk τ ≠ w := by
    intro he
    rcases InfinitePlace.mk_eq_iff.mp he with ht|ht
    · exact hτ ht
    · exact hτ ((IsTotallyReal.complexEmbedding_isReal τ).symm.trans ht)
  have hz := h (InfinitePlace.mk τ)
  rw [show f (InfinitePlace.mk τ) = 1 from ite_eq_right hn, NNReal.coe_one] at hz
  exact hz

end Density.Quat
