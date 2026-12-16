import Density.Concrete
import Density.QMass

open NumberField Module MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane Classical ENNReal
noncomputable section
namespace Density
namespace Quat

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {σ : Places E} {b : 𝓞 E} {R : ℝ}

theorem Family.control [Fintype (normList E R)] (F : Family b R)
    (s : Signature σ (-1) b) {M : ℝ} (hm : 0 < M) (hr : 0 < R)
    (h : (M+1)*covol b < R^(4*finrank ℚ E))
    (hsize : F.mass σ ≤ M*(2:ℝ)^(coverBits * finrank ℚ E))
    (K : Set ℍ) (hc : IsCompact K) (ho : ∀ z : ℍ, ∃ x, s.action x • z ∈ K) :
    AreaControl (s.group K hc ho) := by
  intro H _ A ha
  let o := s.group K hc ho
  let : Countable o.units := o.countable
  have hv := weighted_area o.split H o.injective ha (F.sets s)
    (fun i => (compact_tile s R i.2.val).measurableSet) _ (F.hits s hm hr h)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hm).ne'
    ENNReal.ofReal_ne_top).mp
  refine hv.trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul hm.le]
  exact (F.area s hr).trans (ENNReal.ofReal_le_ofReal hsize)

end Quat

open Quat

/-- The sole remaining estimate in this area argument is a finite sum over
integral norm classes. Neither the group action nor a fundamental domain
enters the conclusion of this input. -/
def MassInput : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Even (finrank ℚ E) →
    (discr E).natAbs ≤ 2^(C*finrank ℚ E) →
    ∀ (σ : E →+* ℂ) (b : 𝓞 E) (_ : Signature σ (-1) b),
      ((Ideal.span {b}).absNorm:ℝ) ≤ 2^(finrank ℚ E) * Real.sqrt (discr E).natAbs →
      ∃ (R M : ℝ) (F : Family b R), 0 < M ∧ 0 < R ∧
        (M+1)*covol b < R^(4*finrank ℚ E) ∧
        letI := (finite_normList (E := E) R).fintype
        F.mass σ ≤ M*(2:ℝ)^(coverBits * finrank ℚ E)

theorem MassInput.control (h : MassInput) : OrderControlInput := by
  intro E _ _ _ he hd σ b s hb
  obtain ⟨R,M,F,hm,hr,hv,hf⟩ := h E he hd σ b s hb
  let := (finite_normList (E := E) R).fintype
  obtain ⟨K,hc,ho⟩ := Quat.compact_cover s
  exact ⟨K,hc,ho,F.control s hm hr hv hf K hc ho⟩

theorem density_from_mass (ranks : Tower.RankInput) (mass : MassInput)
    (topology : SurfaceAreaInput) : DensityTheorem :=
  density_from_control (Tower.tower_of_ranks ranks) mass.control topology

end Density
