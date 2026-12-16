import Transfer.Segment

open Set
namespace Transfer

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

theorem arc_of_isometry (x y : M) (hne : x ≠ y)
    (σ : Icc (0:ℝ) (dist x y) → M) (hi : Isometry σ)
    (hx : σ ⟨0,le_rfl,dist_nonneg⟩ = x)
    (hy : σ ⟨dist x y,dist_nonneg,le_rfl⟩ = y) :
    ∃ c, Arc c 0 (dist x y) ∧ c 0 = x ∧ c (dist x y) = y := by
  let p := projIcc 0 (dist x y) dist_nonneg
  refine ⟨σ ∘ p,⟨dist_pos.mpr hne,?_⟩,?_,?_⟩
  · intro u hu v hv
    simp only [p,Function.comp_apply,projIcc_of_mem dist_nonneg hu,projIcc_of_mem dist_nonneg hv,
      hi.dist_eq,Subtype.dist_eq,Real.dist_eq]
  · simpa only [p,Function.comp_apply,projIcc_of_mem dist_nonneg
      (show (0:ℝ) ∈ Icc 0 (dist x y) from ⟨le_rfl,dist_nonneg⟩)] using hx
  · simpa only [p,Function.comp_apply,projIcc_of_mem dist_nonneg
      (show dist x y ∈ Icc 0 (dist x y) from ⟨dist_nonneg,le_rfl⟩)] using hy

/-- A nearest translate cannot differ from the starting sheet at
distances below half the separation of a fiber. -/
theorem Arc.projection {p : M → N} {s : ℝ} (hs : 0 < s)
    (lower : ∀ x y : M, p x = p y → x ≠ y → s ≤ dist x y)
    (nearest : ∀ x y, ∃ z, p z = p y ∧ dist x z = dist (p x) (p y))
    (lip : ∀ x y, dist (p x) (p y) ≤ dist x y)
    {c : ℝ → M} {a b : ℝ} (h : Arc c a b) :
    UnitLocal (fun t : Icc a b => p (c t)) := by
  intro t _ _
  refine ⟨s/4,by positivity,?_⟩
  intro u v hu hv
  have hsmall : dist (c u) (c v) < s/2 := by
    rw [h.speed u u.property v v.property,← Real.dist_eq]
    change dist u v < _
    linarith [dist_triangle_right u v t]
  obtain ⟨z,hz,he⟩ := nearest (c u) (c v)
  have hsame : z = c v := by
    by_contra hn
    linarith [lower _ _ hz hn,lip (c u) (c v),dist_triangle_left z (c v) (c u)]
  rw [← he,hsame,h.speed u u.property v v.property]

end Transfer
