import Density.GS
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Density.GS

abbrev F₂ := ZMod 2

def augmentation (G : Type) [Group G] : MonoidAlgebra F₂ G →ₐ[F₂] F₂ :=
  MonoidAlgebra.lift _ _ _ (1 : G →* F₂)

abbrev aug (G : Type) [Group G] := RingHom.ker (augmentation G)

theorem finite_group_bound {G : Type} [Group G] [Finite G]
    {d r : ℕ} (p : Presentation (aug G) d r) (hd : 2 ≤ d) : d^2 < 4*r := by
  let : FiniteDimensional F₂ (MonoidAlgebra F₂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G F₂)
  exact relation_bound F₂ p (RingHom.ker_ne_top (augmentation G)) hd

theorem obstruction {G : Type} [Group G] [Finite G] {s t d r : ℕ}
    (p : Presentation (aug G) d r) (hd : t ≤ d+2) (hr : r ≤ d+2+s)
    (h : 4 + 2 * Real.sqrt (3 + (s:ℝ)) < t) : False := by
  have ht : t ≤ (d:ℝ)+2 := by exact_mod_cast hd
  have hpos := Real.sqrt_nonneg (3+(s:ℝ))
  have hd' : (2:ℝ) < d := by linarith
  have hL := finite_group_bound p (show 2 ≤ d by exact_mod_cast hd'.le)
  have hL' : (d:ℝ)^2 < 4 * r := by exact_mod_cast hL
  have hr' : (r:ℝ) ≤ d+2+(s:ℝ) := by exact_mod_cast hr
  have hsq := pow_lt_pow_left₀ (show 2 * Real.sqrt (3+s) < d-2 by linarith)
    (show (0:ℝ) ≤ 2 * Real.sqrt (3+s) by positivity) (show 2 ≠ 0 by decide)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  nlinarith

end Density.GS
