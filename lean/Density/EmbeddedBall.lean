import Density.LargeBalls

open MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
namespace Density
attribute [local instance] slInvariant

/-- A ball of diameter below the displacement bound fits in the quotient. -/
theorem embedded_ball {Γ : Subgroup SL(2,ℝ)} [Countable Γ] {A : Set ℍ}
    (ha : IsFundamentalDomain Γ A volume) (z : ℍ) {r : ℝ}
    (h : ∀ γ : Γ, γ ≠ 1 → ∀ x : ℍ, 2*r < dist x (γ • x)) :
    volume (closedBall z r) ≤ volume A := by
  by_contra! hx
  obtain ⟨x,hx,y,hy,g,hg,he⟩ :=
    ha.exists_ne_one_smul_eq measurableSet_closedBall.nullMeasurableSet hx
  have hh := h g hg x
  rw [he, two_mul] at hh
  apply hh.not_ge
  refine (dist_triangle _ z _).trans (add_le_add (mem_closedBall.mp hx) ?_)
  rw [dist_comm]
  exact mem_closedBall.mp hy

theorem domain_le_cover {Γ : Subgroup SL(2,ℝ)} [Countable Γ] {A : Set ℍ}
    (ha : IsFundamentalDomain Γ A volume) (C : Set ℍ)
    (hc : ∀ z : ℍ, ∃ g : Γ, g • z ∈ C) :
    volume A ≤ volume C := by
  have hs : A ⊆ ⋃ g : Γ, g • C ∩ A := by
    intro x hx
    obtain ⟨g,hg⟩ := hc x
    exact Set.mem_iUnion.mpr ⟨g⁻¹,⟨g • x, hg, inv_smul_smul g x⟩,hx⟩
  rw [ha.measure_eq_tsum C]
  exact (measure_mono hs).trans (measure_iUnion_le _)

end Density
