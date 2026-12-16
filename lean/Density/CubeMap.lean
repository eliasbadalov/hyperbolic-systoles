import Density.TorusCover
import Density.Wave

open MeasureTheory UnitAddTorus Finset
open scoped Classical
noncomputable section
namespace Density.Box

attribute [local instance] Measure.Subtype.measureSpace segment_probability

variable {ι : Type} [Fintype ι]

def coords (M : ι → ι → ℝ) (x : ι → ℝ) (i : ι) := ∑ j, M i j * x j

def torus (M : ι → ι → ℝ) (x : ι → ℝ) : UnitAddTorus ι :=
  fun i => (coords M x i : UnitAddCircle)

def freq (M : ι → ι → ℝ) (w : ι → ℝ) (n : ι → ℤ) (j : ι) :=
  (∑ i, (n i:ℝ) * M i j) * w j

def diff (w : ι → ℝ) (t : Cube ι × Cube ι) (j : ι) := w j * ((t.1 j:ℝ) - (t.2 j:ℝ))

def push (M : ι → ι → ℝ) (w : ι → ℝ) (t : Cube ι × Cube ι) := torus M (diff w t)

theorem continuous_push (M : ι → ι → ℝ) (w : ι → ℝ) : Continuous (push M w) := by
  apply continuous_pi
  intro i
  apply (AddCircle.continuous_mk' (1:ℝ)).comp
    (show Continuous fun t : Cube ι × Cube ι => coords M (diff w t) i by
      unfold coords diff
      fun_prop)

theorem char_push (M : ι → ι → ℝ) (w : ι → ℝ) (n : ι → ℤ) (t : Cube ι × Cube ι) :
    mFourier n (push M w t) =
    ∏ j, wave (freq M w n j) ((t.1 j:ℝ) - (t.2 j:ℝ)) := by
  change (∏ i, fourier (n i) (coords M (diff w t) i : UnitAddCircle)) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, wave, phase, ← Complex.exp_sum]
  apply congrArg Complex.exp
  simp only [coords, diff, freq, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

theorem push_moment (M : ι → ι → ℝ) (w : ι → ℝ) (n : ι → ℤ) :
    ‖moment (Measure.map (push M w) volume) n‖ = ∏ j, ‖amplitude (freq M w n j)‖^2 := by
  rw [moment, integral_map (continuous_push M w).aemeasurable
    (mFourier n).continuous.aestronglyMeasurable]
  simp only [char_push]
  exact diff_integral _

theorem torus_cover [Nonempty ι] (M : ι → ι → ℝ) (w : ι → ℝ) (H : ℝ)
    (hH : 2 * 4^Fintype.card ι < H)
    (hsep : ∀ n ≠ 0, H ≤ ∏ i, |freq M w n i|) :
    Function.Surjective (push M w) := by
  have hsub (a b : ι → ℤ) (h : a ≠ b) : H ≤ ∏ i, |freq M w a i - freq M w b i| := by
    simpa only [freq,Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]
      using hsep (a-b) (sub_ne_zero.mpr h)
  have hm := (continuous_push M w).aemeasurable (μ := volume)
  let μ := Measure.map (push M w) volume
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hc := (isCompact_range (continuous_push M w)).isClosed
  have hs : ∀ᵐ z ∂μ, z ∈ Set.range (push M w) := ae_map_mem_range hc.measurableSet hm
  intro z
  exact cover_of_separation (freq M w) (fun n i => ‖amplitude (freq M w n i)‖^2)
    H hH hsep hsub (fun _ _ => sq_nonneg _)
    (fun _ _ => pow_le_one₀ (norm_nonneg _) (amplitude_le _))
    (fun _ _ => amplitude_decay _) (push_moment M w) hc hs z

omit [Fintype ι] in
theorem in_box {w : ι → ℝ} (hw : ∀ i, 0 < w i) (t : Cube ι × Cube ι) (i : ι) :
    |diff w t i| ≤ w i := by
  rw [diff, abs_mul, abs_of_pos (hw i)]
  have h : |(t.1 i:ℝ)-(t.2 i:ℝ)| ≤ 1 := by
    obtain ⟨h1,h2⟩ := (t.1 i).prop
    obtain ⟨h3,h4⟩ := (t.2 i).prop
    rw [abs_le]
    constructor <;> linarith
  exact mul_le_of_le_one_right (hw i).le h

end Density.Box
