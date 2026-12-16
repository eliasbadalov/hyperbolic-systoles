import Density.CoarseMargin
import Density.EmbeddedBall
import Density.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace Density

structure MeasuredStage (n : ℕ) where
  Γ : Subgroup SL(2,ℝ)
  num : Countable Γ
  compact : IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ))
  g : ℕ
  hg : 2 ≤ g
  marking : Γ ≃* SurfaceGroup g
  F : Set ℍ
  domain : IsFundamentalDomain Γ F volume
  area : (volume F).toReal = 4 * Real.pi * ((g:ℝ)-1)
  upper : Real.log g ≤ (coarseG:ℝ) * scale n
  trace : ∀ γ : Γ, γ ≠ 1 → 2 * Real.exp ((L:ℝ)*scale n/2) < |realTrace γ|

variable {n : ℕ}

theorem MeasuredStage.positive (s : MeasuredStage n) : 0 < (volume s.F).toReal := by
  rw [s.area]
  have hg : 2 ≤ (s.g:ℝ) := by exact_mod_cast s.hg
  exact mul_pos (by positivity) (by linarith)

theorem MeasuredStage.univ (s : MeasuredStage n) : volume (Set.univ : Set ℍ) ≠ 0 := by
  intro h
  have he := measure_mono (μ := volume) (Set.subset_univ s.F)
  rw [h] at he
  exact s.positive.ne' (by rw [nonpos_iff_eq_zero.mp he, ENNReal.toReal_zero])

theorem MeasuredStage.ball_le (s : MeasuredStage n) (z : ℍ) {j : ℕ} (hj : j < n) :
    (volume (closedBall z j)).toReal ≤ 4 * Real.pi * ((s.g:ℝ)-1) := by
  have := s.num
  have ht : 2*(j:ℝ) ≤ L * scale n := by
    have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h
      linarith
    rw [L_eq,scale]
    have hj' : (j:ℝ) < n := by exact_mod_cast hj
    norm_num
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]
  rw [← s.area]
  have hf : volume s.F ≠ ∞ := by
    intro he
    exact s.positive.ne' (by rw [he, ENNReal.toReal_top])
  exact ENNReal.toReal_mono hf (embedded_ball s.domain z fun γ hγ x =>
    ht.trans_lt (displacement_of_trace γ x _ (s.trace γ hγ)))

/-- No lower estimate on an arithmetic reduction image is used. -/
theorem density_of_measured (supply : ∀ b : ℕ, ∃ n > b, Nonempty (MeasuredStage n)) :
    DensityTheorem := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨m,hm⟩
  obtain ⟨_,_,⟨base⟩⟩ := supply 0
  obtain ⟨j,hj⟩ := large_ball UpperHalfPlane.I base.univ (4 * Real.pi * m.toNat)
  obtain ⟨n,hn,⟨s⟩⟩ := supply j
  have ha := hj.trans_le (s.ball_le _ hn)
  have hgm := lt_of_mul_lt_mul_left ha (by positivity : 0 ≤ 4 * Real.pi)
  have hbig : m.toNat < s.g := by
    exact_mod_cast (show (m.toNat:ℝ) < s.g by linarith)
  have pos : 0 < (L:ℝ) * scale n :=
    mul_pos (by rw [L_eq]; norm_num) (scale_pos (by omega))
  obtain ⟨X, -, hs⟩ := surface_of_trace s.hg s.Γ s.compact s.marking pos s.trace
  have hle : (s.g:ℤ) ≤ m :=
    hm ⟨s.g,rfl,s.hg,X,(coarse_gain (by omega) s.upper).trans_le hs⟩
  omega

end Density
