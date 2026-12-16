import Transfer.Uniform
import Transfer.ExactCover

open Density MeasureTheory Real Filter SystolicGrowth.Sewn
open scoped UpperHalfPlane ENNReal
namespace Transfer

theorem area_of_marked (area : MarkedArea) {h : ℕ} (hh : 2 ≤ h) (X : Surface h) : Area X := by
  refine ⟨_,(toChain X).dirichletDomain_isFundamentalDomain UpperHalfPlane.I,?_⟩
  rw [← (toChain X).covolume_eq_dirichletDomain_volume, area hh, ENNReal.toReal_ofReal]
  have : (2:ℝ) ≤ h := by exact_mod_cast hh
  exact mul_nonneg (by positivity) (by linarith)

/-- This amount of slack will pay for comparison of two lifts with
a collapsed boundary. The other inequalities prepare both charts. -/
structure TwoBudget (g : ℕ) : Prop where
  positive : 0 < middleLength g
  margin : middleLength g + 4 * cutRadius (middleLength g) < upperLength g
  embedded : 4 * cutRadius (middleLength g) + middleLength g / 2 < lowerLength g
  small : 2 * cutRadius (middleLength g) + middleLength g / 4 ≤ 2/5 * log g

theorem two_budget : ∀ᶠ g in atTop, TwoBudget g := by
  have ht : Tendsto (fun g : ℕ => log g) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/10000000000 by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 15),ht.eventually hs] with g hg hu
  change 15 ≤ log g at hg
  change ‖log (log g)‖ ≤ 1/10000000000 * ‖log g‖ at hu
  rw [Real.norm_of_nonneg (log_nonneg (by linarith : 1 ≤ log g)),
    Real.norm_of_nonneg (by linarith : 0 ≤ log g)] at hu
  have hp : 0 < middleLength g := by unfold middleLength; linarith
  have hr := cutRadius_le hg hp.le (by unfold middleLength; linarith)
  refine ⟨hp,?_,?_,?_⟩ <;> unfold middleLength at * <;>
    try simp only [lowerLength,upperLength]
  all_goals linarith

abbrev pairGenus (h : ℕ) := 2*(h+1)
noncomputable def halfShift (g h : ℕ) := shift (pairGenus h) (middleLength g / 2)
abbrev TwoPrep (g h : ℕ) (X : Surface (h+1)) :=
  ExerciseGluingPreparation (halfShift g h) (pairGenus h) 2
    (fun _ => h+1) (fun _ => toChain X)

theorem prepare_two (area : MarkedArea) {g h : ℕ} (b : TwoBudget g)
    (hh : 0 < h) (hs : exp (3/5 * log g) ≤ h)
    (X : Surface (h+1)) (hl : lowerLength g ≤ sys X) : Nonempty (TwoPrep g h X) := by
  have ht := b.positive
  have hr : 0 < cutRadius (middleLength g) := Real.arsinh_pos_iff.mpr (by positivity)
  let R := 2 * cutRadius (middleLength g) + middleLength g / 4
  have hv : volume (Metric.ball UpperHalfPlane.I R) < covolume (toChain X).deckGroup ℍ volume := by
    rw [area (by omega),Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    apply lt_of_le_of_lt (volume_ball_le_ofReal_six_mul_exp_four_thirds _ (by unfold R; positivity))
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
    have he : exp (4 * R / 3) ≤ (h:ℝ) :=
      le_trans (exp_le_exp.mpr (by unfold R; linarith [b.small])) hs
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three]) (by positivity))
  obtain ⟨z,hz⟩ := (toChain X).exists_orbit_separated_center_of_volume_lt_covolume _ _ hv
  refine ⟨⟨?_,fun _ => by omega,?_,?_,fun _ => (UpperHalfPlane.I,z),?_⟩⟩
  · rw [halfShift,shift_target]; positivity
  · intro i
    rw [halfShift,shift_target,sys_to]
    linarith [b.embedded]
  · intro i
    simp only [gluingEmbeddedRadius,halfShift,shift_radius,shift_depth,sys_to,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    linarith [b.embedded]
  · intro i
    simpa only [gluingSeparationRadius,halfShift,shift_radius,shift_depth,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),div_div,show (2:ℝ)*2 = 4 by norm_num,R] using hz

end Transfer
