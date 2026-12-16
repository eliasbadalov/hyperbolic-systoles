import EveryGenus37.Bounds
import Mathlib.Data.Nat.Cast.Order.Field

/-! Cost and gcd inequalities of B10. Inputs and outputs here are logarithms
to base two divided by the absolute top degree. -/
noncomputable section
namespace EveryGenus37.Bounds

def alpha : ℝ := 4 / 3 + 37 / 10000
def kappa : ℝ := 333 / 40111

theorem scale : (3 - kappa) * alpha = 4 := by norm_num [kappa, alpha]

def pairs (n : ℕ) (t : ℝ) : ℕ :=
  ⌊(999 : ℝ) / 4000 * n * count t⌋₊ - n / 4

/-- Floor loss, interpolation loss and the entire deleted row are all charged. -/
theorem pairs_bounds {n : ℕ} {t : ℝ} (hn : 0 < n) (l : 28300000 ≤ t) (u : t ≤ 56600000) :
    999 / 4000 * kAff t - 3 / 2 ≤ (pairs n t : ℝ) / n ∧
    (pairs n t : ℝ) / n ≤ 999 / 4000 * kAff t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_, _, a, b⟩ := count_bounds l u
  let x := (999 : ℝ) / 4000 * n * count t
  have hx : 0 ≤ x := by unfold x; positivity
  have floorL := Nat.lt_floor_add_one x
  have floorU := Nat.floor_le hx
  have row : ((n / 4 : ℕ) : ℝ) ≤ n / 4 := by
    simpa using (Nat.cast_div_le (m := n) (n := 4) (α := ℝ))
  have loss : (⌊x⌋₊ : ℝ) ≤ pairs n t + ((n / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show ⌊x⌋₊ ≤ pairs n t + n / 4 by unfold pairs x; omega)
  have gain : (pairs n t : ℝ) ≤ ⌊x⌋₊ := by
    exact_mod_cast (Nat.sub_le ⌊x⌋₊ (n / 4))
  change (999 : ℝ) / 4000 * n * count t < _ at floorL
  change _ ≤ (999 : ℝ) / 4000 * n * count t at floorU
  constructor
  · apply (le_div_iff₀ hn').2
    linarith only [hone, hn', floorL, loss, row, mul_lt_mul_of_pos_left a hn']
  · apply (div_le_iff₀ hn').2
    linarith only [floorU, gain, mul_le_mul_of_nonneg_left b hn'.le]

def excess (t : ℝ) : ℝ := kappa * t + 604 + 33549 - 999 / 4000 * kAff t
def gcdCap (t : ℝ) : ℝ := 215001 / 4000 * kAff t - 3299209
def gcdGoal (t : ℝ) : ℝ := (2 - 2 * kappa) * t - 200000

theorem endpoints :
    excess 28300000 < -5626 ∧ excess 56600000 < -19718 ∧
    gcdCap 28300000 + 104000 < gcdGoal 28300000 ∧
    gcdCap 56600000 + 2630000 < gcdGoal 56600000 := by
  norm_num [excess, kappa, kAff, gcdCap, gcdGoal]

theorem margins {t : ℝ} (l : 28300000 ≤ t) :
    excess t < -5626 ∧ gcdCap t + 104000 < gcdGoal t ∧
    99 / 100 * ((3 - kappa) * t) < 3 * t + 594 - 999 / 4000 * kAff t - 162 := by
  unfold excess gcdCap gcdGoal kAff kappa
  constructor
  · linarith
  constructor <;> linarith

/-- D is the logarithmic root discriminant, Z is the combined zeta and
retained Euler correction, C covers both reserve factors, H is log₂(4π²),
and V is the normalized norm of the anchor level. The wide box estimate
V ≤ t+201 suffices. No detector factor is dropped. -/
theorem anchor_budget {n : ℕ} {t D Z C H V A : ℝ}
    (hn : 0 < n) (l : 28300000 ≤ t) (u : t ≤ 56600000)
    (d : 0 ≤ D) (d' : D ≤ 22366) (z : 0 ≤ Z) (z' : Z ≤ 1)
    (c : 0 ≤ C) (c' : C ≤ 1) (h : 5 ≤ H) (h' : H ≤ 6)
    (v : t + 200 ≤ V) (v' : V ≤ t + 201)
    (area : A = 3 / 2 * D + Z + C - H + 3 * V - (pairs n t : ℝ) / n) :
    3 * t + 594 - 999 / 4000 * kAff t ≤ A ∧
    A ≤ 3 * t + 603 + 33549 - 999 / 4000 * kAff t := by
  obtain ⟨a, b⟩ := pairs_bounds hn l u
  constructor <;> linarith

theorem normalized_bounds {n : ℕ} {t D Z C H V A ν₁ νe B G : ℝ}
    (hn : 0 < n) (l : 28300000 ≤ t) (u : t ≤ 56600000)
    (d : 0 ≤ D) (d' : D ≤ 22366) (z : 0 ≤ Z) (z' : Z ≤ 1)
    (c : 0 ≤ C) (c' : C ≤ 1) (h : 5 ≤ H) (h' : H ≤ 6)
    (v : t + 200 ≤ V) (v' : V ≤ t + 201)
    (area : A = 3 / 2 * D + Z + C - H + 3 * V - (pairs n t : ℝ) / n)
    (del : A - 162 ≤ B) (del' : B ≤ A)
    (base : ν₁ ≤ 27 * count t - 1700000)
    (depth : t + 200 - νe < D + 47)
    (lcm : G ≤ A - (3 * νe - 2 * ν₁)) :
    99 / 100 * ((3 - kappa) * t) ≤ B ∧ B ≤ A ∧
    A ≤ (3 - kappa) * t - 5000 ∧ G ≤ gcdGoal t := by
  obtain ⟨a, b⟩ := anchor_budget hn l u d d' z z' c c' h h' v v' area
  obtain ⟨x, y, w⟩ := margins l
  have k := (count_bounds l u).2.2.2
  unfold excess at x
  unfold gcdCap at y
  refine ⟨by linarith only [a, w, del], del', by linarith only [x, b], ?_⟩
  linarith only [lcm, b, depth, d', base, k, y]

end EveryGenus37.Bounds
