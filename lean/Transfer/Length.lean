import Transfer.Statement
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Real.Pi.Bounds

open Filter Real
namespace Transfer

noncomputable def cutRadius (L : ℝ) := arsinh (L / (2 * π))

theorem cutLength (L : ℝ) : 2 * π * sinh (cutRadius L) = L := by
  rw [cutRadius, sinh_arsinh]
  field_simp [pi_ne_zero]

/-- The seam of circumference L consumes at most log t radially. -/
theorem cutRadius_le {t L : ℝ} (ht : 15 ≤ t) (hp : 0 ≤ L) (hl : L ≤ (14 / 5) * t) :
    cutRadius L ≤ log t := by
  let x := L / (2 * π)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 7 * t / 15 := by
    unfold x
    rw [div_le_iff₀ (by positivity : 0 < 2 * π)]
    nlinarith [Real.pi_gt_three]
  have hsq : √(1 + x ^ 2) ≤ x + 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  rw [← Real.exp_le_exp, cutRadius, exp_arsinh, exp_log (by linarith : 0 < t)]
  change x + √(1 + x ^ 2) ≤ t
  linarith

/-- Simultaneous slack for a strict final coefficient, embedded collars
and the two-center separation estimate. No uniformity in the number of
pieces is required. -/
theorem length_budget {δ ε : ℝ} (hd : 0 ≤ δ) (hlt : δ < ε) (he : ε ≤ 1 / 30) :
    ∀ᶠ g : ℕ in atTop, ∃ L : ℝ, 0 < L ∧
      (4 / 3 + δ) * log g < L ∧
      2 * (cutRadius (2 * L) + L / 2) < (4 / 3 + ε) * log g ∧
      2 * cutRadius (2 * L) + L / 2 ≤ (7 / 10 : ℝ) * log g := by
  have ht : Tendsto (fun g : ℕ => log g) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_id_atTop.bound (show 0 < (ε - δ) / 10 by linarith))
  filter_upwards [ht.eventually (eventually_ge_atTop 15), ht.eventually hs] with g hg hu
  let t := log (g : ℝ)
  change 15 ≤ t at hg
  have ht' : 0 < t := by linarith
  change ‖log t‖ ≤ (ε - δ) / 10 * ‖t‖ at hu
  rw [Real.norm_of_nonneg (Real.log_nonneg (show 1 ≤ t by linarith)),
    Real.norm_of_nonneg ht'.le] at hu
  let L := (4 / 3 + (δ + ε) / 2) * t
  have hL : 0 < L := mul_pos (by linarith) ht'
  have hL' : 2 * L ≤ 14 / 5 * t := by
    rw [show L = (4 / 3 + (δ + ε) / 2) * t by rfl,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) ht'.le
  have hr := cutRadius_le hg (by positivity) hL'
  refine ⟨L,hL,?_,?_,?_⟩
  · exact mul_lt_mul_of_pos_right (by linarith) ht'
  · change _ < (4 / 3 + ε) * t
    unfold L
    linarith [mul_pos (sub_pos.mpr hlt) ht']
  · change _ ≤ (7 / 10 : ℝ) * t
    unfold L
    linarith [mul_le_mul_of_nonneg_right he ht'.le,
      mul_le_mul_of_nonneg_right hlt.le ht'.le]

theorem upgrade {δ : ℝ} (hd : 1 / 400000 ≤ δ) (h : AllGenusGain δ) : TransferTheorem := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply eventually_atTop.2
  refine ⟨(N : ℤ),fun m hm => ?_⟩
  have hm' : 0 ≤ m := by omega
  obtain ⟨hg,X,hX⟩ := hN m.toNat (by omega)
  refine ⟨m.toNat,by omega,hg,X,lt_of_le_of_lt ?_ hX⟩
  exact mul_le_mul_of_nonneg_right (by linarith)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m.toNat by omega)))

end Transfer
