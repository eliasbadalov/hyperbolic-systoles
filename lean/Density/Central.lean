import Density.RootStep

open NumberField Module
open scoped NumberField
namespace Density.Tower

/-- Remaining arithmetic bound. For the trivial action on F₂, the
two-cocycle and coboundary equations are written out in Relators.
This ranges over all finite families of inequivalent cocycles. -/
def CentralInput : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k],
    finrank ℚ k = 2 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [IsTotallyReal L] [IsGalois k L],
    ∀ e : ℕ, finrank k L = 2^e → differentIdeal (𝓞 k) (𝓞 L) = ⊤ →
    (∀ p ∈ S, MarkedSplit k L p) → (∀ e', Occurs k S e' → e' ≤ e) →
    GS.CentralBound (L ≃ₐ[k] L) (GS.generators (L ≃ₐ[k] L) + 2 + S.card)

theorem rank_of_central (h : CentralInput) : RankInput := by
  apply rank_of_arithmetic
  intro k kf kn kt hk S T hd hs ht L lf ln la lt lg e he hu hsp hmax
  exact ⟨genus_roots hk hd (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
    (fun q hq => (ht q hq).2.2) he hu hsp hmax,
    h k hk S hs L e he hu hsp hmax⟩

theorem tower_of_central (h : CentralInput) : RealTowerInput :=
  tower_of_ranks (rank_of_central h)

end Density.Tower
