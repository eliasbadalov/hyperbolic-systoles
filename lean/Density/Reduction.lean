import Density.Geometry
import Density.Margin
import Mathlib.Data.Set.Finite.Lattice

open scoped MatrixGroups UpperHalfPlane
namespace Density

/-- All logarithms below are natural. δ, ζ, ρ, denom, J and level stand
for the logs of Δ, ζ_E(2), N(r)−1, (4π²)^n, the full finite group
order and N(N). This intermediate lemma uses just their inequalities. -/
structure LogVolume (n g : ℕ) where
  δ : ℝ
  ζ : ℝ
  ρ : ℝ
  denom : ℝ
  J : ℝ
  level : ℝ
  discr : 0 ≤ δ ∧ δ ≤ (C:ℝ) * scale n
  zeta : 0 ≤ ζ ∧ ζ ≤ scale n
  ram : 0 ≤ ρ ∧ ρ ≤ scale n
  denominator : 0 ≤ denom ∧ denom ≤ 6 * scale n
  box : (A:ℝ) * scale n ≤ level ∧ level ≤ ((A:ℝ)+1) * scale n
  order : 2*level ≤ J ∧ J ≤ 3*level
  genus : Real.log ((g:ℝ)-1) =
    3/2*δ + ζ + ρ - denom + J - (U:ℝ)/4 * scale n

theorem density_of_groups
    (supply : ∀ m : ℕ, ∃ n g : ℕ, m < n ∧ 2 ≤ g ∧
      Nonempty (LogVolume n g) ∧ ∃ Γ : Subgroup SL(2, ℝ),
        IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) ∧
        Nonempty (Γ ≃* SurfaceGroup g) ∧
        ∀ γ : Γ, γ ≠ 1 → 2 * Real.exp ((L:ℝ) * scale n / 2) < |realTrace γ|) :
    DensityTheorem := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨m, hm⟩
  obtain ⟨n, g, hmn, hg, ⟨v⟩, Γ, hc, ⟨mark⟩, ht⟩ := supply m.toNat
  have hn : 0 < n := by omega
  obtain ⟨hng, upper⟩ := volume_bounds hn hg v.discr.1 v.discr.2 v.zeta.1 v.zeta.2
    v.ram.1 v.ram.2 v.denominator.1 v.denominator.2 v.box.1 v.box.2 v.order.1 v.order.2 v.genus
  have pos : 0 < (L:ℝ) * scale n := mul_pos (by rw [L_eq]; norm_num) (scale_pos hn)
  obtain ⟨X, -, hs⟩ := surface_of_trace hg Γ hc mark pos ht
  have hgm : (g:ℤ) ≤ m := hm ⟨g, rfl, hg, X, (strict_gain hn upper).trans_le hs⟩
  omega

end Density
