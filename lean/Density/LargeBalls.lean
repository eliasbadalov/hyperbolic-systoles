import Density.IndexArea
import Mathlib.MeasureTheory.Measure.Continuity

open MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
namespace Density

attribute [local instance] slInvariant

theorem ball_sup (z : ℍ) :
    volume (Set.univ : Set ℍ) = ⨆ n : ℕ, volume (closedBall z n) := by
  have hm : Monotone (fun n : ℕ => closedBall z n) :=
    fun _ _ h => closedBall_subset_closedBall (Nat.cast_le.mpr h)
  rw [← hm.measure_iUnion, iUnion_closedBall_nat]

theorem disjoint_copy (z : ℍ) (r : ℝ) :
    ∃ g : SL(2,ℝ), Disjoint (closedBall z r) (g • closedBall z r) := by
  obtain ⟨y,hy⟩ : ∃ y : ℍ, y ∉ closedBall z (2*r) := by
    by_contra! h
    have he := Set.eq_univ_of_forall h
    exact NoncompactSpace.noncompact_univ (X := ℍ) (he ▸ isCompact_closedBall z (2*r))
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq SL(2,ℝ) z y
  refine ⟨g,Set.disjoint_left.mpr ?_⟩
  rintro _ hx ⟨w,hw,rfl⟩
  apply hy
  rw [mem_closedBall, two_mul]
  refine (dist_triangle _ (g • w) _).trans (add_le_add ?_ (mem_closedBall.mp hx))
  rw [dist_smul, dist_comm]
  exact mem_closedBall.mp hw

/-- A nonzero invariant measure has arbitrarily large mass on compact balls.
Only nonvanishing is needed, obtainable from one surface's positive area. -/
theorem large_ball (z : ℍ) (h : volume (Set.univ : Set ℍ) ≠ 0) (B : ℝ) :
    ∃ n : ℕ, B < (volume (closedBall z n)).toReal := by
  have hu : volume (Set.univ : Set ℍ) = ∞ := by
    by_contra hfin
    apply h
    have he : 2 * volume (Set.univ : Set ℍ) ≤ volume (Set.univ : Set ℍ) := by
      conv_lhs => rw [ball_sup z, ENNReal.mul_iSup]
      apply iSup_le
      intro n
      obtain ⟨g,hg⟩ := disjoint_copy z n
      rw [two_mul]
      have hsum := measure_union' (μ := volume) hg measurableSet_closedBall
      rw [measure_smul] at hsum
      rw [← hsum]
      exact measure_mono (Set.subset_univ _)
    rw [two_mul] at he
    exact nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left hfin (by simpa using he))
  rw [ball_sup z] at hu
  have hx := (ENNReal.ofReal_lt_top (r := B)).trans_eq hu.symm
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hx
  have hb : B ≤ (ENNReal.ofReal B).toReal := by
    rcases le_total 0 B with hb|hb
    · exact (ENNReal.toReal_ofReal hb).symm.le
    · exact hb.trans ENNReal.toReal_nonneg
  exact ⟨n, hb.trans_lt
    ((ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (isCompact_closedBall z (n:ℝ)).measure_ne_top).mpr hn)⟩

end Density
