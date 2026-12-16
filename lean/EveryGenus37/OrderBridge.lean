import EveryGenus37.Bridge
import EveryGenus37.Depth

open Filter Finset Real Density
noncomputable section
namespace EveryGenus37
open Bounds

theorem room_order {n k A g : ℕ} (hn : 0 < n) (hk : k ≤ 2097152) (ha : 0 < A)
    (hg : 0 < g) (high : bits n A ≤ (3 - kappa) * level n g - 1000) :
    4 * ((k + 2) * A + k + 2) ≤ g := by
  rw [scale_level] at high
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := mul_le_mul_of_nonneg_right high (units hn).le
  rw [sub_mul, units_cancel hn, units_cancel hn] at hc
  have hl := mul_le_mul_of_nonneg_right h logTwo.le
  have pow : (2 : ℝ) ^ 25 * A ≤ g := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith only [hc, hl, logTwo]
  have hpow : 2 ^ 25 * A ≤ g := by exact_mod_cast pow
  have hmul := Nat.mul_le_mul_right A hk
  nlinarith only [hmul, hpow, hk, ha]

/-- The input at this point may give any shifted genus dividing the
prescribed one. No exact formula for the image of the reduction map is
needed. The bound on A is before logarithmic simplification. -/
theorem assemble_order (sew : SlitSewing) {g n A : ℕ} {t : ℝ} (hg : 2 ≤ g)
    (place : PlacementAt g) (hn : 0 < n) (ht : t = level n g)
    (l : 28300000 ≤ t) (u : t ≤ 56600000) {p e B U : Fin (count t) → ℕ}
    (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) (he : ∀ i, 1 ≤ e i)
    (base : nuOne p ≤ 27 * count t - 1700000)
    (depth : t + 200 - nu p e < (seedBits t : ℝ) + 47)
    (ha : 0 < A) (factor : ∀ i, B i * U i = A)
    (div : ∀ i, p i ^ (n * (3 * e i - 2)) ∣ U i)
    (area : bits n A ≤ 89/40 * (seedBits t : ℝ) + 1500 + 3 * (t+201) -
      (pairs n t : ℝ) / n)
    (anchor : ∃ a, a ∣ A ∧ ∃ X : Surface (a+1), lengthGoal g ≤ sys X)
    (del : ∀ i, ∃ b, b ∣ B i ∧ ∃ X : Surface (b+1), lengthGoal g ≤ sys X) :
    ∃ X : Surface g, lengthGoal g ≤ sys X := by
  have lc := gcd_bits hn ha factor hp inj he div
  obtain ⟨hi,hc⟩ := order_slack hn l u le_rfl area base depth lc
  have hh : 0 < common A B := Nat.gcd_pos_of_pos_left _ ha
  have hpos : 0 < g := by omega
  have room := room_order hn (count_bounds l u).2.1 ha hpos (ht ▸ hi)
  have sm := gcd_power hn (show 0 < (g : ℝ) by positivity)
    (show 0 < (common A B : ℝ) by positivity) (ht ▸ u) (ht ▸ hc)
  obtain ⟨a,had,X,hx⟩ := anchor
  refine assemble sew hg place B U ha factor room sm
    (complete_index ha had (length_pos hg) X hx) ?_
  intro i
  obtain ⟨b,hbd,Y,hy⟩ := del i
  have hb : 0 < B i := Nat.pos_of_mul_pos_right (by rw [factor]; exact ha : 0 < B i * U i)
  exact complete_index hb hbd (length_pos hg) Y hy

end EveryGenus37
