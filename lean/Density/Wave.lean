import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Real
open scoped ComplexConjugate
noncomputable section
namespace Density.Box

attribute [local instance] Measure.Subtype.measureSpace

abbrev Segment := Set.Icc (0:ℝ) 1

theorem segment_probability : IsProbabilityMeasure (volume : Measure Segment) := by
  constructor
  change Measure.comap (Subtype.val : Segment → ℝ) volume Set.univ = 1
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  simp [Segment]
  change volume (Set.Icc (0:ℝ) 1) = 1
  simp [Real.volume_Icc]

attribute [local instance] segment_probability

def phase (x : ℝ) : ℂ := 2 * Real.pi * Complex.I * x

def wave (x t : ℝ) := Complex.exp (phase x * t)

theorem wave_norm (x t : ℝ) : ‖wave x t‖ = 1 := by
  rw [wave,Complex.norm_exp]
  simp [phase]

theorem wave_sub (x t u : ℝ) : wave x (t-u) = wave x t * conj (wave x u) := by
  unfold wave phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [Complex.ofReal_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

def amplitude (x : ℝ) := ∫ t : Segment, wave x t

theorem amplitude_le (x : ℝ) : ‖amplitude x‖ ≤ 1 := by
  unfold amplitude
  apply (norm_integral_le_integral_norm (μ := volume) (fun t : Segment => wave x t)).trans
  simp only [wave_norm, integral_const, probReal_univ,one_smul,le_refl]

theorem amplitude_decay (x : ℝ) : 4*x^2*‖amplitude x‖^2 ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : ‖phase x‖ = 2 * Real.pi * |x| := by
    simp [phase,abs_of_pos Real.pi_pos]
  have hn : phase x ≠ 0 := norm_pos_iff.mp (by rw [hp]; positivity)
  have hi : amplitude x = (Complex.exp (phase x) - 1) / phase x := by
    unfold amplitude
    rw [integral_subtype measurableSet_Icc (wave x), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    unfold wave
    rw [integral_exp_mul_complex hn]
    simp
  have he : ‖Complex.exp (phase x)‖ = 1 := by simpa [wave] using wave_norm x 1
  have hb : ‖amplitude x‖ * (2 * Real.pi * |x|) ≤ 2 := by
    rw [hi, ← hp, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    exact (norm_sub_le _ _).trans (by rw [he,norm_one]; norm_num)
  have h : 2 * |x| * ‖amplitude x‖ ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi
      (show 0 ≤ |x| * ‖amplitude x‖ by positivity)]
  have ht := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, sq_abs, one_pow] at ht
  norm_num at ht
  exact ht

variable {ι : Type} [Fintype ι]
abbrev Cube (ι : Type) := ι → Segment

theorem cube_integral (x : ι → ℝ) :
    (∫ t : Cube ι, ∏ i, wave (x i) (t i)) = ∏ i, amplitude (x i) :=
  integral_fintype_prod_volume_eq_prod (fun i (t : Segment) => wave (x i) t)

theorem diff_integral (x : ι → ℝ) :
    ‖∫ t : Cube ι × Cube ι, ∏ i, wave (x i) ((t.1 i:ℝ) - (t.2 i:ℝ))‖ =
      ∏ i, ‖amplitude (x i)‖^2 := by
  simp only [wave_sub, Finset.prod_mul_distrib, ← map_prod]
  rw [Measure.volume_eq_prod,integral_prod_mul (fun t : Cube ι => ∏ i, wave (x i) (t i))
    (fun t : Cube ι => conj (∏ i, wave (x i) (t i))), integral_conj, cube_integral,
    norm_mul,Complex.norm_conj,← pow_two,norm_prod,Finset.prod_pow]

end Density.Box
