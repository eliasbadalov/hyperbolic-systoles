import EveryGenus37.Statement
import EveryGenus37.BoundsCosts
import Density.Geometry

open Density Set
open scoped UpperHalfPlane
noncomputable section
namespace EveryGenus37

def lengthGoal (g : ℕ) := Bounds.alpha * Real.log g + 1

theorem length_pos {g : ℕ} (hg : 2 ≤ g) : 0 < lengthGoal g := by
  have h := Real.log_nonneg (show 1 ≤ (g : ℝ) by exact_mod_cast (show 1 ≤ g by omega))
  unfold lengthGoal Bounds.alpha
  linarith

def Directed (c : ℝ → ℍ) (L : ℝ) : Prop :=
  ∀ s ∈ Icc 0 (L/2), ∀ t ∈ Icc 0 (L/2), dist (c s) (c t) = dist s t

/-- Parameterized lifts specify arclength in the two cores. All choices
of deck translate are tested, to control the actual quotient distances. -/
def Matched {p q r : ℕ} (X : Surface p) (Y : Surface q) (L : ℝ)
    (a b : Fin (r+1) → ℝ → ℍ) : Prop :=
  (∀ i, Directed (a i) L) ∧
  (∀ i, Directed (b i) L) ∧
  ∀ i j, i ≠ j → ∀ s ∈ Icc 0 (L/2), ∀ t ∈ Icc 0 (L/2),
    ∀ (γ : X.Γ) (δ : Y.Γ),
      L/4 < dist (a i s) (γ • a j t) ∧
      L/4 < dist (b i s) (δ • b j t) ∧
      L < dist (a i s) (γ • a j t) + dist (b i s) (δ • b j t)

/-- The missing geometric implication for a specified slit configuration.
The output genus includes one extra handle for each seam after the first. -/
def SlitSewing : Prop :=
  ∀ {p q r : ℕ} {L : ℝ}, 2 ≤ p → 2 ≤ q → 0 < L →
    ∀ (X : Surface p) (Y : Surface q), L ≤ sys X → L ≤ sys Y →
    ∀ a b : Fin (r+1) → ℝ → ℍ, Matched X Y L a b →
      ∃ Z : Surface (p+q+r), L ≤ sys Z

def PlacementAt (g : ℕ) : Prop :=
  ∀ {p q r : ℕ}, 2 ≤ p → 2 ≤ q →
    g ≤ 4*(p-1) → g ≤ 4*(q-1) →
    (r : ℝ) < (g : ℝ) ^ (2 - Bounds.alpha - 1/10000) →
    ∀ (X : Surface p) (Y : Surface q), lengthGoal g ≤ sys X → lengthGoal g ≤ sys Y →
    ∃ a b : Fin (r+1) → ℝ → ℍ, Matched X Y (lengthGoal g) a b

theorem single_slit (sew : SlitSewing) {p q : ℕ} {L : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hl : 0 < L)
    (X : Surface p) (Y : Surface q) (hx : L ≤ sys X) (hy : L ≤ sys Y) :
    ∃ Z : Surface (p+q), L ≤ sys Z := by
  let a : Fin 1 → ℝ → ℍ := fun _ t => ⟨⟨0,Real.exp t⟩,Real.exp_pos t⟩
  have h (i : Fin 1) : Directed (a i) L :=
    fun s _ t _ => (UpperHalfPlane.isometry_vertical_line 0).dist_eq s t
  exact sew (r := 0) hp hq hl X Y hx hy a a
    ⟨h,h,fun i j ne => False.elim (ne (by omega))⟩

end EveryGenus37
