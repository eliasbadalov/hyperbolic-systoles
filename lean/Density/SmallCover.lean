import Density.Unsigned
import Density.SquareMatrix
import Density.CoverIndex
import Density.BigGenus

open NumberField Module MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane ENNReal
noncomputable section
namespace Density

variable {E : Type} [Field E] [NumberField E] {σ : E →+* ℂ}

def SmallCover (o : FullGroup σ) : Prop :=
  ∃ K : Set ℍ, IsCompact K ∧ (∀ z : ℍ, ∃ y, o.split y • z ∈ K) ∧
    (volume K).toReal ≤ (2:ℝ)^(coverBits * finrank ℚ E)

/-- A bound on the area of any finite-index fundamental domain, normalized
by the subgroup index. No choice of a fundamental set for the full group. -/
def AreaControl (o : FullGroup σ) : Prop :=
  ∀ (H : Subgroup o.units) [H.FiniteIndex] (F : Set ℍ),
    IsFundamentalDomain (H.map o.split) F volume →
      volume F ≤ H.index * ENNReal.ofReal ((2:ℝ)^(coverBits * finrank ℚ E))

theorem SmallCover.control {o : FullGroup σ} (h : SmallCover o) : AreaControl o := by
  intro H _ F hf
  let : Countable o.units := o.countable
  obtain ⟨K,hcomp,hcK,hb⟩ := h
  apply (cover_index o.split H hcK hf).trans
  apply mul_le_mul_right
  simpa only [ENNReal.ofReal_toReal hcomp.measure_ne_top] using ENNReal.ofReal_le_ofReal hb

/-- Only an integral model at odd levels, with traces under the actual
quotient map. No constraint on the size of the image. -/
def OddMatrices (o : FullGroup σ) : Prop :=
  ∀ N : 𝓞 E, N ≠ 0 → IsCoprime (2:𝓞 E) N →
    ∃ u : o.units →* SL(2,𝓞 E ⧸ (Ideal.span {N})^2),
      ∀ y : o.units, Ideal.Quotient.mk _ (o.tr y) = Matrix.trace (u y).val

def QuaternionCoverInput : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Even (finrank ℚ E) →
    (discr E).natAbs ≤ 2^(C*finrank ℚ E) →
    ∃ (σ : E →+* ℂ) (o : FullGroup σ), SmallCover o ∧ OddMatrices o

theorem measure_stage (topology : SurfaceAreaInput) (o : FullGroup σ) (hK : AreaControl o)
    (H : Subgroup o.units) [H.FiniteIndex] {N h : ℕ}
    (hi : H.index * 2^h ≤ N^3) (hc : 4*h = finrank ℚ E * U)
    (hu : Real.log N ≤ ((A:ℝ)+1)*scale (finrank ℚ E))
    (ht : ∀ γ : H.map o.split, γ ≠ 1 → 2 * cutoff (finrank ℚ E) < |realTrace γ|) :
    Nonempty (MeasuredStage (finrank ℚ E)) := by
  have hn := finrank_pos (R := ℚ) (M := E)
  have hp : 0 < (L:ℝ) * scale (finrank ℚ E) :=
    mul_pos (by rw [L_eq]; norm_num) (scale_pos hn)
  let : Countable o.units := o.countable
  let : Countable (H.map o.split) :=
    Function.Surjective.countable (H.equivMapOfInjective o.split o.injective).surjective
  obtain ⟨K,hcomp,hcK⟩ := o.compact_cover
  have hq := compact_subgroup_image H o.split K hcomp hcK
  obtain ⟨g,F,hg,⟨hm⟩,hf,ha⟩ :=
    topology (H.map o.split) hq ⟨_,hp, fun γ hγ z => displacement_of_trace γ z _ (ht γ hγ)⟩
  refine ⟨H.map o.split,inferInstance,hq,g,hg,hm,F,hf,ha,?_,ht⟩
  apply coarse_log_bound hn hg (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H))) hc hi hu
  have hle := hK H F hf
  have hle' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top H.index) ENNReal.ofReal_ne_top) hle
  rw [ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hle'
  have hg' : 2 ≤ (g:ℝ) := by exact_mod_cast hg
  exact (le_mul_of_one_le_left (by linarith : 0 ≤ (g:ℝ)-1)
    (by linarith [Real.two_le_pi] : 1 ≤ 4*Real.pi)).trans
    hle'

end Density
