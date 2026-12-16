import Transfer.Rebase
import Transfer.Into
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Real SystolicGrowth.Sewn
open scoped UpperHalfPlane
namespace Transfer

/-- Consequence of the hyperbolic midpoint inequality with an arbitrary
comparison center. A locally geodesic segment in a ball has length at
most the diameter if its two endpoints are in that ball. -/
theorem diameter {s : ℝ} (p q m o : ℍ)
    (h : 2 * cosh (s / 2) * cosh (dist o m) ≤ cosh (dist o p) + cosh (dist o q)) :
    s ≤ 2 * max (dist o p) (dist o q) := by
  let r := max (dist o p) (dist o q)
  have hr : 0 ≤ r := le_trans dist_nonneg (le_max_left _ _)
  have hp : cosh (dist o p) ≤ cosh r := cosh_strictMonoOn.monotoneOn
    dist_nonneg hr (le_max_left _ _)
  have hq : cosh (dist o q) ≤ cosh r := cosh_strictMonoOn.monotoneOn
    dist_nonneg hr (le_max_right _ _)
  have hle : cosh (s/2) ≤ cosh r := by
    nlinarith [one_le_cosh (s/2),one_le_cosh (dist o m)]
  rw [cosh_le_cosh,abs_of_nonneg hr] at hle
  change s ≤ 2*r
  linarith [le_abs_self (s/2)]

/-- Measurements of a seam-free segment in one original component.
Here p,q are endpoints of a close lift in the actual upper half-plane. -/
structure Chord {h : ℕ} (X : ClosedHyperbolicSurface h) (A B : ℍ) (s r : ℝ) where
  p : ℍ
  q : ℍ
  first : dist A p ≤ 2*r
  last : dist B q ≤ 2*r
  length : dist p q ≤ s
  ball : ∀ o, s ≤ 2 * max (dist o p) (dist o q)

namespace Chord
variable {h : ℕ} {X : ClosedHyperbolicSurface h} {A B : ℍ} {s r : ℝ}

theorem cost (d : Chord X A B s r) : dist A B ≤ s + 4*r := by
  have hd := dist_triangle d.p d.q B
  rw [dist_comm d.q B] at hd
  linarith [dist_triangle A d.p B,d.length,d.first,d.last]

theorem returning (d : Chord X A B s r) (hs : 4*r < s) : A ≠ B := by
  rintro rfl
  have := (d.ball A).trans (mul_le_mul_of_nonneg_left (max_le d.first d.last)
    (by norm_num : (0:ℝ) ≤ 2))
  linarith

theorem closed (d : Chord X A B s r) (hp : 0 < s) (hs : 4*r < X.systole)
    (he : project X d.p = project X d.q) : A ≠ B := by
  rintro rfl
  have ht := dist_triangle d.p A d.q
  rw [dist_comm d.p A] at ht
  have heq := project_unique X he (by linarith [d.first,d.last])
  have := d.ball d.p
  rw [← heq,dist_self,max_self] at this
  linarith

end Chord
end Transfer
