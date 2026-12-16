import Density.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Density.Quat

theorem definite_bounds {a b : ℝ} (ha : a < 0) (hb : b < 0) (x : Q a b) :
    x.re^2 ≤ nrd x ∧ (-a)*x.imI^2 ≤ nrd x ∧
    (-b)*x.imJ^2 ≤ nrd x ∧ (a*b)*x.imK^2 ≤ nrd x := by
  rw [nrd_eq]
  have hi : 0 ≤ (-a)*x.imI^2 := mul_nonneg (neg_nonneg.mpr ha.le) (sq_nonneg _)
  have hj : 0 ≤ (-b)*x.imJ^2 := mul_nonneg (neg_nonneg.mpr hb.le) (sq_nonneg _)
  have hk : 0 ≤ (a*b)*x.imK^2 := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le hb.le)
    (sq_nonneg _)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [sq_nonneg x.re]

theorem definite_zero {a b : ℝ} (ha : a < 0) (hb : b < 0) (x : Q a b) (h : nrd x = 0) :
    x = 0 := by
  obtain ⟨he,hi,hj,hk⟩ := definite_bounds ha hb x
  rw [h] at he hi hj hk
  have vanish (c z : ℝ) (hc : 0 < c) (hz : c*z^2 ≤ 0) : z = 0 := by
    by_contra hn
    exact (mul_pos hc (sq_pos_of_ne_zero hn)).not_ge hz
  exact QuaternionAlgebra.ext (vanish 1 _ one_pos (by simpa using he))
    (vanish _ _ (neg_pos.mpr ha) hi) (vanish _ _ (neg_pos.mpr hb) hj)
    (vanish _ _ (mul_pos_of_neg_of_neg ha hb) hk)

variable {E : Type} [Field E] {a b : E}

/-- A single definite real place proves the global algebra is division. -/
abbrev division (τ : E →+* ℝ) (ha : τ a < 0) (hb : τ b < 0) : DivisionRing (Q a b) :=
  DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : nrd x = 0
    · right
      apply change_injective τ.injective
      rw [map_zero]
      exact definite_zero ha hb _ (by rw [nrd_change,h,map_zero])
    · exact Or.inl (unit_of_nrd x h)

theorem definite_trace (τ : E →+* ℝ) (ha : τ a < 0) (hb : τ b < 0) (x : Q a b)
    (hx : nrd x = 1) : |τ (2*x.re)| ≤ 2 := by
  have h := (definite_bounds ha hb (changeRing τ a b x)).1
  rw [nrd_change,hx,map_one] at h
  change (τ x.re)^2 ≤ 1 at h
  rw [map_mul,map_ofNat,abs_le]
  constructor <;> nlinarith

end Density.Quat
