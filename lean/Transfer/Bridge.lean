import Transfer.Statement
import Transfer.Sew.SystolicCore

open SystolicGrowth.Sewn
namespace Transfer

/-- The same action and the same surface-group marking. -/
def toChain {g : ℕ} (X : Density.Surface g) : ClosedHyperbolicSurface g :=
  ⟨X.Γ,X.discrete,X.free,X.compact,X.marking⟩

def fromChain {g : ℕ} (X : ClosedHyperbolicSurface g) : Density.Surface g :=
  ⟨X.deckGroup,X.discrete,X.free,X.compactQuotient,inferInstance,X.marking⟩

@[simp] theorem from_to {g : ℕ} (X : Density.Surface g) :
    fromChain (toChain X) = X := rfl

@[simp] theorem to_from {g : ℕ} (X : ClosedHyperbolicSurface g) :
    toChain (fromChain X) = X := rfl

@[simp] theorem sys_to {g : ℕ} (X : Density.Surface g) :
    (toChain X).systole = Density.sys X := rfl

@[simp] theorem sys_from {g : ℕ} (X : ClosedHyperbolicSurface g) :
    Density.sys (fromChain X) = X.systole := rfl

end Transfer
