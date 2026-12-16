import Density.Central
import Density.SignCohomology

open NumberField Module
open scoped NumberField
namespace Density.Tower

def UnramifiedSigns : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [NumberField k] [NumberField L] [Algebra k L]
    [IsTotallyReal k] [IsTotallyReal L] [IsGalois k L],
    ∀ e : ℕ, finrank k L = 2^e → differentIdeal (𝓞 k) (𝓞 L) = ⊤ → SignSplitting k L

def TerminalSquares : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k],
    finrank ℚ k = 2 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [IsTotallyReal L] [IsGalois k L],
    ∀ e : ℕ, finrank k L = 2^e → differentIdeal (𝓞 k) (𝓞 L) = ⊤ →
    (∀ p ∈ S, MarkedSplit k L p) → (∀ e', Occurs k S e' → e' ≤ e) →
    InvariantBound k L (GS.generators (L ≃ₐ[k] L) + 2 + S.card)

theorem central_of_arithmetic (hs : UnramifiedSigns) (hb : TerminalSquares) : CentralInput := by
  intro k kf kn kt hk S hp L lf ln la lt lg e he hu hm hx
  exact central_from_squareclasses k L (hs k L e he hu) (hb k hk S hp L e he hu hm hx)

end Density.Tower
