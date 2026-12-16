import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-! A coning map with image no wider than the original loop. Ordinary
affine interpolation is sufficient in the upper half-plane because each
hyperbolic ball is a Euclidean ball with a different center. -/

open Metric Set
open scoped UpperHalfPlane unitInterval

noncomputable section
namespace EveryGenus37.Slit

def segment (z y : ℍ) (t : I) : ℍ :=
  ⟨(1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • (y : ℂ), by
    simp only [Complex.add_im, Complex.smul_im, UpperHalfPlane.coe_im, smul_eq_mul]
    have ht := t.property
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact z.im_pos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) z.im_pos.le)
        (mul_pos h y.im_pos)⟩

theorem segment_continuous {A : Type*} [TopologicalSpace A]
    {f g : A → ℍ} {u : A → I} (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    Continuous (fun a => segment (f a) (g a) (u a)) := by
  unfold segment
  apply Continuous.upperHalfPlaneMk
  fun_prop

theorem segment_zero (z y : ℍ) : segment z y 0 = z := by
  apply UpperHalfPlane.coe_injective
  simp [segment]

theorem segment_one (z y : ℍ) : segment z y 1 = y := by
  apply UpperHalfPlane.coe_injective
  simp [segment]

theorem segment_refl (z : ℍ) (t : I) : segment z z t = z := by
  apply UpperHalfPlane.coe_injective
  change (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • (z : ℂ) = (z : ℂ)
  rw [← add_smul, sub_add_cancel, one_smul]

theorem segment_ball {z y o : ℍ} {r : ℝ} (hz : dist z o < r) (hy : dist y o < r) (t : I) :
    dist (segment z y t) o < r := by
  let B := ((↑) : ℍ → ℂ) '' ball o r
  have hb : Convex ℝ B := by
    unfold B
    rw [UpperHalfPlane.image_coe_ball]
    exact convex_ball _ _
  have hx : ((segment z y t : ℍ) : ℂ) ∈ B := hb
    (show (z : ℂ) ∈ B from ⟨z, hz, rfl⟩)
    (show (y : ℂ) ∈ B from ⟨y, hy, rfl⟩)
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  obtain ⟨x, hx', he⟩ := hx
  rw [← UpperHalfPlane.coe_injective he]
  exact hx'

def cone (z : I → ℍ) (p : I × I) : ℍ := segment (z p.2) (z 0) p.1

theorem cone_continuous {z : I → ℍ} (hz : Continuous z) : Continuous (cone z) :=
  segment_continuous (hz.comp continuous_snd) continuous_const continuous_fst

theorem cone_diameter {z : I → ℍ} {r : ℝ} (hd : ∀ s t, dist (z s) (z t) < r)
    (p q : I × I) : dist (cone z p) (cone z q) < r := by
  have h (s : I) : dist (z s) (cone z q) < r := by
    rw [dist_comm]
    exact segment_ball (hd q.2 s) (hd 0 s) q.1
  exact segment_ball (h p.2) (h 0) p.1

end EveryGenus37.Slit

