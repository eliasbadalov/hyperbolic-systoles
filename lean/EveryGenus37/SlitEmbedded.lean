import EveryGenus37.SlitMatched

/-! Systole makes each directed slit isometric in the quotient.
Distinct lifts of that slit stay at least L/2 apart. -/

open Density Set SystolicGrowth
open scoped UpperHalfPlane

namespace EveryGenus37.Slit

variable {p : ℕ} {X : Surface p} {c : ℝ → ℍ} {L s t : ℝ}

theorem other_lift_cost (hx : L ≤ sys X) (hc : Directed c L)
    (hs : s ∈ Icc 0 (L / 2)) (ht : t ∈ Icc 0 (L / 2)) (γ : X.Γ) (hne : γ ≠ 1) :
    L / 2 ≤ dist (c s) (γ • c t) := by
  have hd := Transfer.lower hx γ hne (c t)
  have hst : dist (c t) (c s) ≤ L / 2 := by
    rw [hc t ht s hs, Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  linarith [dist_triangle (c t) (c s) (γ • c t)]

theorem arc_distance (hx : L ≤ sys X) (hc : Directed c L)
    (hs : s ∈ Icc 0 (L / 2)) (ht : t ∈ Icc 0 (L / 2)) :
    (base X).liftOrbitDist (c s) (c t) = dist s t := by
  apply le_antisymm
  · simpa only [one_smul, hc s hs t ht] using (base X).liftOrbitDist_le (c s) (c t) 1
  obtain ⟨γ, he⟩ := (base X).exists_liftOrbitDist_eq_dist (c s) (c t)
  rw [he]
  by_cases hγ : γ = 1
  · rw [hγ, one_smul, hc s hs t ht]
  refine le_trans ?_ (other_lift_cost hx hc hs ht γ hγ)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

theorem projected_injective (hx : L ≤ sys X) (hc : Directed c L) :
    InjOn (fun t => Quotient.mk (MulAction.orbitRel X.Γ ℍ) (c t)) (Icc 0 (L / 2)) := by
  intro s hs t ht he
  have h := arc_distance hx hc hs ht
  let Q : ℍ → (base X).Carrier := Quotient.mk (MulAction.orbitRel (base X).deckGroup ℍ)
  change dist (Q (c s)) (Q (c t)) = dist s t at h
  change Q (c s) = Q (c t) at he
  rw [he, dist_self] at h
  exact dist_eq_zero.mp h.symm

end EveryGenus37.Slit

