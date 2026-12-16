import EveryGenus37.BoundsFourier
import Density.TraceBasis

/-! Dual-lattice form of the weighted equidistribution estimate.
The test function is arbitrary and can be translated by every coset. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box MeasureTheory UnitAddTorus NumberField Module Finset
open scoped NumberField nonZeroDivisors Classical
attribute [local instance] Measure.Subtype.measureSpace segment_probability

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]

theorem ideal_offzero {I : Ideal (𝓞 E)} (hI : I ≠ ⊥)
    (b : Basis (Place E) ℚ E)
    (hb : ((I : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).restrictScalars ℤ =
      Submodule.span ℤ (Set.range b))
    (w : Place E → ℝ) (hw : ∀ i, 0 < w i)
    (space : (12 : ℝ) ^ finrank ℚ E ≤
      (∏ i, w i) / ((discr E).natAbs * (I.absNorm : ℝ))) :
    OffZero (Measure.map (quadPush (dualMatrix b) w) volume) ((1/24 : ℝ) ^ finrank ℚ E) := by
  have card : Fintype.card (Place E) = finrank ℚ E := Embeddings.card E ℂ
  let : Nonempty (Place E) := Fintype.card_pos_iff.mp (finrank_pos.trans_eq card.symm)
  have ni := Int.natAbs_pos.mpr (discr_ne_zero E)
  have hn : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hd : 0 < (discr E).natAbs * (I.absNorm : ℝ) := by positivity
  rw [← card]
  apply quad_tail
  intro n ne
  rw [card]
  apply space.trans
  rw [div_le_iff₀ hd]
  have v := mul_le_mul_of_nonneg_right (norm_separation hI b hb n ne)
    (prod_pos (s := univ) (fun i _ => hw i)).le
  simp only [freq, abs_mul, abs_of_pos (hw _), prod_mul_distrib]
  rw [one_mul] at v
  exact v.trans_eq (by ring)

theorem ideal_test {I : Ideal (𝓞 E)} (hI : I ≠ ⊥)
    (w : Place E → ℝ) (hw : ∀ i, 0 < w i)
    (space : (12 : ℝ) ^ finrank ℚ E ≤
      (∏ i, w i) / ((discr E).natAbs * (I.absNorm : ℝ))) :
    ∃ b : Basis (Place E) ℚ E,
      ((I : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).restrictScalars ℤ =
        Submodule.span ℤ (Set.range b) ∧
      ∀ f : C(UnitAddTorus (Place E), ℂ),
        ‖(∫ t : Quad (Place E), f (quadPush (dualMatrix b) w t)) -
          ∫ z, f z ∂haar (Place E)‖ ≤
        (1 / 24 : ℝ) ^ finrank ℚ E * ∫ z, ‖f z‖ ∂haar (Place E) := by
  obtain ⟨b, hb⟩ := ideal_basis I hI
  refine ⟨b,hb,fun f => ?_⟩
  have hm := (quad_cont (dualMatrix b) w).aemeasurable (μ := volume)
  have : IsProbabilityMeasure (Measure.map (quadPush (dualMatrix b) w) volume) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have h := continuous_bound (ideal_offzero hI b hb w hw space) f
  rw [integral_map hm f.continuous.aestronglyMeasurable] at h
  exact h

end EveryGenus37.Bounds
