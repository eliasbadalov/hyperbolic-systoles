import EveryGenus37.ConformalDensity
import Transfer.Sew.HyperbolicCurveLength
import Transfer.Sew.MetricLoopCompactness
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A straight chart chord lifts on each closed sector with variation
bounded by the maximum Poincaré density times the Euclidean chord. -/
open Set Metric MeasureTheory SystolicGrowth.Sewn
open scoped UpperHalfPlane ENNReal NNReal
namespace EveryGenus37.Conformal
open Slit

private theorem path_var (p : ℝ → ℍ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ContDiffOn ℝ 1 (fun t => (p t : ℂ)) (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv (fun u => (p u : ℂ)) t‖ / (p t).im ≤ C) :
    eVariationOn (fun t : unitInterval => p t) univ ≤ ENNReal.ofReal C := by
  let K : ℝ≥0 := ⟨C,hC⟩
  have hk : ENNReal.ofReal C = (K : ℝ≥0∞) := by
    change ENNReal.ofReal (K:ℝ) = (K:ℝ≥0∞)
    simp
  have bound (a b : unitInterval) (hab : a ≤ b) :
      edist (p a) (p b) ≤ (K : ℝ≥0∞) * edist a b := by
    have h : Icc (a:ℝ) (b:ℝ) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc a.property.1 b.property.2
    have hb := hyperbolic_dist_le_poincare_lintegral (hd.mono h)
      (show (a:ℝ) ≤ b from hab) (fun t _ => (p t).im_pos)
    rw [edist_dist]
    refine hb.trans ?_
    calc
      _ ≤ ∫⁻ _t : ℝ in Icc (a:ℝ) (b:ℝ), ENNReal.ofReal C := by
        apply setLIntegral_mono' measurableSet_Icc
        exact fun t ht => ENNReal.ofReal_le_ofReal (hs t (h ht))
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, edist_dist, Subtype.dist_eq, Real.dist_eq,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b from hab))]
        exact congrArg (· * ENNReal.ofReal ((b:ℝ)-a)) hk
  have hl : LipschitzWith K (fun t : unitInterval => p t) := by
    intro a b
    rcases le_total a b with h | h
    · exact bound _ _ h
    · rw [edist_comm, edist_comm a b]
      exact bound _ _ h
  rw [hk]
  exact eVariationOn_unitInterval_le_of_lipschitz ⟨_,hl.continuous⟩ hl

variable {U : Set ℂ} {x y : ℂ} {B : ℝ}

private theorem segment_bound (f : ℂ → ℍ) (d : ℂ → ℂ)
    (hU : Convex ℝ U) (hu : U ⊆ ball 0 1) (hx : x ∈ U) (hy : y ∈ U)
    (hd : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt (fun u => (f u : ℂ)) (d z) z)
    (hc : ∀ z ∈ U, ‖d z‖ / (f z).im ≤ B) :
    eVariationOn (fun t : unitInterval =>
      f ((1-(t:ℝ)) • x + (t:ℝ) • y)) univ ≤ ENNReal.ofReal (B * dist x y) := by
  let c (t : ℝ) := (1-t) • x + t • y
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ U :=
    hU hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hf : DifferentiableOn ℂ (fun u => (f u : ℂ)) (ball 0 1) := fun z hz =>
    (hd z (by simpa only [mem_ball, dist_zero_right] using hz)).differentiableAt.differentiableWithinAt
  have hB : 0 ≤ B := (div_nonneg (norm_nonneg _) (f x).im_pos.le).trans (hc x hx)
  apply path_var (f ∘ c) (mul_nonneg hB dist_nonneg)
  · exact ((hf.contDiffOn (n := 1) isOpen_ball).restrict_scalars ℝ).comp
      (show ContDiffOn ℝ 1 c (Icc 0 1) by unfold c; fun_prop) (fun t ht => hu (hm t ht))
  intro t ht
  have dc : HasDerivAt c (y-x) t := by
    convert (((hasDerivAt_id' t).const_sub 1).smul_const x).add
      ((hasDerivAt_id' t).smul_const y) using 1
    simp [sub_eq_add_neg, add_comm]
  have hf' := hd (c t) (by simpa only [mem_ball, dist_zero_right] using hu (hm t ht))
  have dg := hf'.comp t dc
  change ‖deriv ((fun u => (f u : ℂ)) ∘ c) t‖ / (f (c t)).im ≤ _
  rw [dg.deriv, norm_mul, mul_div_right_comm, ← dist_eq_norm, dist_comm y x]
  exact mul_le_mul_of_nonneg_right (hc _ (hm t ht)) dist_nonneg

theorem disk_segment (w : Frames) (s : ℝ) (b : Bool) (hU : Convex ℝ U)
    (hu : U ⊆ ball 0 1) (hx : x ∈ U) (hy : y ∈ U) (hc : ∀ z ∈ U, diskDensity z ≤ B) :
    eVariationOn (fun t : unitInterval => diskPoint w s b
      ((1-(t:ℝ)) • x + (t:ℝ) • y)) univ ≤ ENNReal.ofReal (B * dist x y) := by
  refine segment_bound (diskPoint w s b) (diskDeriv w s b) hU hu hx hy
    (fun _ => diskPoint_deriv w s b) ?_
  intro z hz
  exact (disk_speed w s b (by simpa only [mem_ball, dist_zero_right] using hu hz)).trans_le (hc z hz)

theorem cone_segment (w : Frames) (s : ℝ) (b : Bool) (hU : Convex ℝ U)
    (hu : U ⊆ ball 0 1) (hx : x ∈ U) (hy : y ∈ U) (hc : ∀ z ∈ U, coneDensity z ≤ B) :
    eVariationOn (fun t : unitInterval => diskPoint w s b
      (((1-(t:ℝ)) • x + (t:ℝ) • y)^2)) univ ≤ ENNReal.ofReal (B * dist x y) := by
  refine segment_bound (fun z => diskPoint w s b (z^2)) (fun z => diskDeriv w s b (z^2) * (2*z))
    hU hu hx hy (fun _ => tip_deriv w s b) ?_
  intro z hz
  exact (tip_speed w s b (by simpa only [mem_ball, dist_zero_right] using hu hz)).trans_le (hc z hz)

end EveryGenus37.Conformal
