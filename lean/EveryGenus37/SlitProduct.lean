import EveryGenus37.Slit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
Taxicab balls in independent samples. For a radial distance D with
P(D ≤ r) ≤ A (exp r − 1), the layer cake of (exp (R − D) − 1)₊
is bounded by A exp R times the integral of 1/(1+t) up to exp R − 1.
This retains the coefficient R exp R without a shell-rounding loss.
-/

open MeasureTheory Set Real

namespace EveryGenus37.Slit

variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {μ : Measure Ω} {ν : Measure Ψ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def Radial (μ : Measure Ω) (d : Ω → ℝ) (A : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → μ.real {x | d x ≤ r} ≤ A * (exp r - 1)

private theorem kernel_integral {R : ℝ} (hR : 0 ≤ R) :
    (∫ t in Ioc 0 (exp R - 1), 1 / (1 + t)) = R := by
  rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr (one_le_exp_iff.mpr hR)),
    intervalIntegral.integral_comp_add_left (fun t : ℝ => 1 / t) 1,
    add_zero, add_sub_cancel, integral_one_div_of_pos zero_lt_one (exp_pos R),
    div_one, log_exp]

private theorem kernel_integrable (C R : ℝ) :
    IntegrableOn (fun t => C * (1 / (1 + t))) (Ioc 0 (exp R - 1)) := by
  have h : ContinuousOn (fun t => C * (1 / (1 + t))) (Icc 0 (exp R - 1)) := by
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add continuousOn_id) ?_)
    exact fun t ht => (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne'
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem radial_integral {R A : ℝ} {d : Ω → ℝ}
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    (h : Radial μ d A) :
    (∫ x, max 0 (exp (R - d x) - 1) ∂μ) ≤ A * exp R * R := by
  let f (x : Ω) := max 0 (exp (R - d x) - 1)
  have h0 (x : Ω) : 0 ≤ f x := le_max_left _ _
  have hb (x : Ω) : f x ≤ exp R - 1 :=
    max_le (sub_nonneg.mpr (one_le_exp_iff.mpr hR))
      (sub_le_sub (exp_le_exp.mpr (sub_le_self _ (hd0 x))) le_rfl)
  have hf : Integrable f μ := by
    refine (integrable_const (exp R - 1)).mono' ?_ (ae_of_all μ (fun x => ?_))
    · exact (measurable_const.max
        ((measurable_const.sub hd).exp.sub measurable_const)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (h0 x)]; exact hb x
  change (∫ x, f x ∂μ) ≤ _
  rw [hf.integral_eq_integral_Ioc_meas_le (ae_of_all μ h0) (ae_of_all μ hb)]
  calc
    _ ≤ ∫ t in Ioc 0 (exp R - 1), A * exp R * (1 / (1 + t)) := by
      refine integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg))
        (kernel_integrable _ _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := add_pos zero_lt_one ht.1
      have hu := (Real.log_le_iff_le_exp ht').mpr (show 1 + t ≤ exp R by linarith [ht.2])
      have sub : {x | t ≤ f x} ⊆ {x | d x ≤ R - log (1 + t)} := by
        intro x hx
        have hs := (le_max_iff.mp hx).resolve_left ht.1.not_ge
        exact le_sub_comm.mpr ((Real.log_le_iff_le_exp ht').mpr (by linarith))
      refine (measureReal_mono sub).trans ((h _ (sub_nonneg.mpr hu)).trans ?_)
      rw [exp_sub, exp_log ht']
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hA).trans_eq
        (by ring)
    _ = _ := by rw [integral_const_mul, kernel_integral hR]

theorem product_ball {R A B : ℝ} {d : Ω → ℝ} {e : Ψ → ℝ}
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : Measurable d) (he : Measurable e) (hd0 : ∀ x, 0 ≤ d x) (he0 : ∀ y, 0 ≤ e y)
    (a : Radial μ d A) (b : Radial ν e B) :
    (μ.prod ν).real {p | d p.1 + e p.2 ≤ R} ≤ A * B * R * exp R := by
  let S : Set (Ω × Ψ) := {p | d p.1 + e p.2 ≤ R}
  have hs : MeasurableSet S :=
    measurableSet_le ((hd.comp measurable_fst).add (he.comp measurable_snd)) measurable_const
  have hi : Integrable (S.indicator (1 : Ω × Ψ → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hi]
  have hbound (x : Ω) : (∫ y, S.indicator 1 (x, y) ∂ν) ≤
      B * max 0 (exp (R - d x) - 1) := by
    let T : Set Ψ := {y | e y ≤ R - d x}
    have heq : (fun y => S.indicator (1 : Ω × Ψ → ℝ) (x, y)) = T.indicator 1 := by
      funext y
      simp only [S, T, indicator, mem_ofPred_eq, le_sub_iff_add_le', Pi.one_apply]
    rw [heq, integral_indicator_one (measurableSet_le he measurable_const)]
    by_cases hx : 0 ≤ R - d x
    · exact (b _ hx).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hB)
    · have hT : T = ∅ := eq_empty_of_forall_notMem fun y hy => hx ((he0 y).trans hy)
      change ν.real T ≤ _
      rw [hT, measureReal_empty]
      exact mul_nonneg hB (le_max_left _ _)
  have hh : Integrable (fun x => max 0 (exp (R - d x) - 1)) μ := by
    refine (integrable_const (exp R)).mono' ?_ (ae_of_all μ (fun x => ?_))
    · exact (measurable_const.max
        ((measurable_const.sub hd).exp.sub measurable_const)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (exp_pos R).le ((sub_le_self _ zero_le_one).trans
        (exp_le_exp.mpr (sub_le_self _ (hd0 x))))
  refine (integral_mono hi.integral_prod_left (hh.const_mul B) hbound).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (radial_integral hR hA hd hd0 a) hB).trans_eq (by ring)

end EveryGenus37.Slit

