import Transfer.Lifts
import Transfer.Fold

open SystolicGrowth.Sewn Set Density
open scoped UpperHalfPlane
namespace Transfer

variable {h g : ℕ} {X : ClosedHyperbolicSurface h} {C : ℝ}
    {P : Twins X C g} {o : ℍ} {M : Type*} [MetricSpace M]

/-- These are the unscaled, local facts about the two-piece quotient
needed from the native metric. Distances on its cover are path lengths.
The circumference is four times the gluing depth. -/
structure NativeGeometry (P : Twins X C g) (π : M → P.GluedCarrier) : Prop where
  arcs : ∀ x y : M, x ≠ y → ∃ c, Arc c 0 (dist x y) ∧ c 0 = x ∧ c (dist x y) = y
  closed : IsClosed (seam P)
  inj : ∀ i : Fin 2, Function.Injective (fun x : P.ChainComponent i => P.gluedMk ⟨i,x⟩)
  cost : ∀ {c : ℝ → M} {a b}, Arc c a b → π (c a) ∈ seam P → π (c b) ∈ seam P →
    ¬ MapsTo (π ∘ c) (Icc a b) (seam P) → targetSystole C g ≤ b-a
  wind : ∀ {c : ℝ → M} {a b}, Arc c a b → π (c a) = π (c b) →
    MapsTo (π ∘ c) (Icc a b) (seam P) → 2 * targetSystole C g ≤ b-a
  lift : ∀ {c : ℝ → M} {a b}, Arc c a b → MapsTo (π ∘ c) (Ioo a b) (seam P)ᶜ →
    ∃ (i : Fin 2) (δ : Icc a b → P.ChainComponent i),
      Continuous δ ∧ (∀ t : Icc a b, π (c t) = P.gluedMk ⟨i,δ t⟩) ∧
      UnitLocal (fun t => (δ t).val)

theorem NativeGeometry.displace {π : M → P.GluedCarrier} (N : NativeGeometry P π)
    (mid : Midpoint) (D : Pinch P o)
    (hs : 4 * gluingRadius C g < X.systole)
    (hr : 4 * gluingRadius C g < targetSystole C g)
    (hp : Continuous π) (F : M → ℍ) (hf : Continuous F)
    (he : ∀ y, project X (F y) = D.map (π y))
    (τ : M → M) (hτ : Isometry τ) (free : ∀ y, τ y ≠ y) (deck : ∀ y, π (τ y) = π y)
    (u : X.deckGroup) (hu : ∀ y, F (τ y) = u • F y)
    (x : M) (hx : dist x (τ x) < 2 * targetSystole C g) :
    u ≠ 1 ∧ ∃ w : ℍ, dist w (u • w) ≤ dist x (τ x) + 4 * gluingRadius C g := by
  refine short_deck (X := X) (S := π ⁻¹' seam P) (o := o) X.orbitProjection_isCoveringMap
    (L := 2 * targetSystole C g) hf hs (by linarith) N.arcs (N.closed.preimage hp) ?_ ?_ τ hτ free ?_ ?_ ?_ u hu x hx
  · intro y hy
    exact (he y).trans (D.seam_constant _ hy)
  · intro c a b h ha hb hn
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using N.cost h ha hb hn
  · intro y hy
    change π (τ y) ∈ seam P
    rw [deck]
    exact hy
  · intro c a b h hτ' hi
    exact N.wind h (by rw [← hτ',deck]) hi
  · intro c a b h ho
    obtain ⟨i,δ,hδ,hi,hl⟩ := N.lift h ho
    obtain ⟨d,hd⟩ := D.compare mid hs π F hf he h i δ hδ hi hl (N.inj i)
    exact ⟨d,fun ht => hd (by rw [← ht,deck])⟩

end Transfer
