import Transfer.Into
import Transfer.Sew.SurfacePunctureRetraction

open SystolicGrowth.Sewn Metric
open scoped UpperHalfPlane unitInterval
namespace Transfer

/-- The deformation is supported in the doubled ball. A point moved
there and its image therefore differ by at most four radii. -/
theorem push {h : ℕ} (X : ClosedHyperbolicSurface h) (o : ℍ) (r : ℝ)
    (hr : 0 < r) (hs : 4*r < X.systole) : Push X o r := by
  have hl : r < 2*r := by linarith
  have hu : 2 * (2*r) < X.systole := by linarith
  let b (q : X.CenterPuncturedCarrier o) :=
    X.puncturePushFn o r (2*r) hl hu (1,q)
  have hb : Continuous b :=
    (X.puncturePushFn_continuous o r (2*r) hl hu).comp (continuous_const.prodMk continuous_id)
  refine ⟨b,hb,X.puncturePushFn_one_not_mem_inner o r (2*r) hl hu,?_⟩
  intro q
  by_cases hq : q.val ∈ X.orbitBall o (2*r)
  · rcases X.puncturePushFn_mem_outer_or_eq o r (2*r) hl hu (1,q) with h|h
    · change b q ∈ X.orbitBall o (2*r) at h
      rw [← X.carrier_ball_eq_orbitBall,mem_ball] at h hq
      have hh := dist_triangle (b q) (project X o) q.val
      rw [dist_comm (project X o) q.val] at hh
      change dist (b q) (project X o) < 2*r at h
      change dist q.val (project X o) < 2*r at hq
      linarith
    · change b q = q.val at h
      rw [h,dist_self]; positivity
  · have hq' : q.val ∉ X.orbitBall o r := by
      rw [← X.carrier_ball_eq_orbitBall] at hq ⊢
      exact fun h => hq (ball_subset_ball hl.le h)
    have he : b q = q.val := X.puncturePushFn_fixed o r (2*r) hl hu (1,q) hq'
    rw [he,dist_self]; positivity

end Transfer
