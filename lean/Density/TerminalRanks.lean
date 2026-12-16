import Density.Terminal
import Density.Minimal

open NumberField Module
open scoped NumberField
namespace Density.Tower

/-- Rank estimates in characteristic two. The first concerns the
augmentation quotient I/I², the second the coinvariants of its
first relation module. -/
def RankInput : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k],
    finrank ℚ k = 2 → ∀ S T : Finset ℕ, Disjoint S T →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) →
    (∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs) →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [IsTotallyReal L] [IsGalois k L],
    ∀ e : ℕ, finrank k L = 2^e → differentIdeal (𝓞 k) (𝓞 L) = ⊤ →
    (∀ p ∈ S, MarkedSplit k L p) → (∀ e', Occurs k S e' → e' ≤ e) →
    T.card ≤ GS.generators (L ≃ₐ[k] L) + 2 ∧
    ∀ c : GS.FirstCover (L ≃ₐ[k] L), GS.relations c ≤ GS.generators (L ≃ₐ[k] L) + 2 + S.card

theorem terminal_of_ranks (ranks : RankInput) : TerminalPresentationInput := by
  intro k kf kn kt hk S T hd hs ht L lf ln la lt lg e he hu hsp hmax
  have hp : IsPGroup 2 (L ≃ₐ[k] L) :=
    IsPGroup.of_card ((IsGalois.card_aut_eq_finrank k L).trans he)
  obtain ⟨c⟩ := GS.first_cover hp
  obtain ⟨hd',hr'⟩ := ranks k hk S T hd hs ht L e he hu hsp hmax
  exact ⟨_,_,hd',hr' c,GS.presentation hp c⟩

theorem tower_of_ranks (ranks : RankInput) : RealTowerInput :=
  real_tower (terminal_of_ranks ranks)

end Density.Tower
