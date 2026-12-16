import EveryGenus37.ConformalDensity
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! On an overlap, the two local developments differ by a single
oriented hyperbolic isometry. Recover the complex derivative of the
coordinate change, with its exact length multiplier. -/
open Filter SystolicGrowth.Sewn
open scoped Topology UpperHalfPlane
namespace EveryGenus37.Conformal
open Slit

theorem change_of_developments {F G : ℂ → ℍ} {g : ℂ → ℂ} {z u v : ℂ}
    (hc : ContinuousAt g z) (γ : Frames)
    (he : ∀ᶠ w in 𝓝 z, G (g w) = γ • F w)
    (hf : HasDerivAt (fun w => (F w : ℂ)) u z)
    (hg : HasDerivAt (fun w => (G w : ℂ)) v (g z)) (hv : v ≠ 0) :
    DifferentiableAt ℂ g z ∧ ‖deriv g z‖ * (‖v‖ / (G (g z)).im) = ‖u‖ / (F z).im := by
  have hd := (gluingDeckComplex_hasDerivAt γ (F z).im_pos).comp z hf
  have h := HasDerivAt.of_comp_left hc hg hd hv (by
    filter_upwards [he] with w hw
    simp only [Function.comp_apply, hw, gluingDeckComplex_coe])
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv, norm_div, he.self_of_nhds, ← mul_div_assoc, div_mul_cancel₀ _
    (norm_ne_zero_iff.mpr hv)]
  exact gluingDeckComplexDeriv_poincare_speed γ (F z) u

noncomputable def density (m : ℕ) (z : ℂ) :=
  if m = 1 then diskDensity z else coneDensity z

theorem development (w : Frames) (t : ℝ) (b : Bool) {m : ℕ} (hm : m = 1 ∨ m = 2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ u : ℂ, HasDerivAt (fun v : ℂ => (diskPoint w t b (v^m) : ℂ)) u z ∧
      ‖u‖ / (diskPoint w t b (z^m)).im = density m z ∧
      (m = 1 ∨ z ≠ 0 → u ≠ 0) := by
  rcases hm with rfl | rfl
  · simp only [pow_one, density, ite_true]
    exact ⟨_, diskPoint_deriv w t b hz, disk_speed w t b hz, fun _ => diskDeriv_ne w t b hz⟩
  · refine ⟨_, tip_deriv w t b hz, tip_speed w t b hz, ?_⟩
    intro h
    exact mul_ne_zero (diskDeriv_ne w t b (norm_square_lt hz))
      (mul_ne_zero (by norm_num) (h.resolve_left (by decide)))

theorem change {w w' γ : Frames} {t t' : ℝ} {b b' : Bool} {m n : ℕ}
    {g : ℂ → ℂ} {z : ℂ} (hc : ContinuousAt g z)
    (hm : m = 1 ∨ m = 2) (hn : n = 1 ∨ n = 2)
    (hz : ‖z‖ < 1) (hy : ‖g z‖ < 1) (hreg : n = 1 ∨ g z ≠ 0)
    (he : ∀ᶠ x in 𝓝 z, diskPoint w' t' b' ((g x)^n) = γ • diskPoint w t b (x^m)) :
    DifferentiableAt ℂ g z ∧ ‖deriv g z‖ * density n (g z) = density m z := by
  obtain ⟨u,hf,h₁,_⟩ := development w t b hm hz
  obtain ⟨v,hg,h₂,hr⟩ := development w' t' b' hn hy
  rw [← h₁, ← h₂]
  exact change_of_developments (F := fun x => diskPoint w t b (x^m))
    (G := fun x => diskPoint w' t' b' (x^n)) hc γ he hf hg (hr hreg)

end EveryGenus37.Conformal
