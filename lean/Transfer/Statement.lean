import Density.Statement
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter
namespace Transfer

/-- The goal uses the frozen uniformization, genus marking and systole.
The quantifier runs over EVERY integer above one threshold. -/
def TransferTheorem : Prop :=
  ∀ᶠ m : ℤ in atTop, ∃ g : ℕ, m = (g : ℤ) ∧ 2 ≤ g ∧
    ∃ X : Density.Surface g,
      Density.sys X > ((4 : ℝ) / 3 + 1 / 400000) * Real.log (g : ℝ)

/-- Useful for keeping all losses in the proof explicit. -/
def AllGenusGain (δ : ℝ) : Prop :=
  ∀ᶠ g : ℕ in atTop, 2 ≤ g ∧ ∃ X : Density.Surface g,
    Density.sys X > ((4 : ℝ) / 3 + δ) * Real.log (g : ℝ)

end Transfer
