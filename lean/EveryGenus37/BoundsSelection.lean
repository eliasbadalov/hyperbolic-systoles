import EveryGenus37.BoundsMatching

/-! One actual sample for all rows, including the cost of every profile. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset

variable {S I O R : Type*} [Fintype S] [Fintype I] [Fintype O] [Fintype R]

theorem row_cost {w : S → ℝ} {hit : O → I → Bool → S → Bool}
    {bad : I → S → Bool} {m ε Q : ℝ}
    (hw : ∀ s, 0 ≤ w s) (total : ∑ s, w s = 1)
    (hr : (Fintype.card I : ℝ) = 2 ^ 240) (hm : 0 < m) (hm' : m ≤ 2 ^ 108)
    (hq : 2 ^ 32 ≤ Q) (he : 0 ≤ ε) (he' : ε ≤ 1 / 100000000)
    (ho : (Fintype.card O : ℝ) ≤ m ^ 2 / 4)
    (partition : ∀ i s, flag (bad i s) +
      ∑ o, (flag (hit o i true s) + flag (hit o i false s)) = 1)
    (units : ∀ i, avg w (fun s => flag (bad i s)) ≤ (1 + ε) / Q)
    (tests : ∀ o, SideTests w (hit o) (2 / m ^ 2) ε) :
    avg w (fun s => (Fintype.card I : ℝ) - 2 * matched hit s) <
      Fintype.card I * (1 / 1000 : ℝ) := by
  have hp : 0 < (Fintype.card I : ℝ) := by rw [hr]; positivity
  apply (expected_unmatched hw total hp hm he ho partition units tests).trans_lt
  apply mul_lt_mul_of_pos_left _ hp
  rw [hr]
  exact unmatched_small hm.le hm' hq he'

theorem support_lt {w f : S → ℝ} {c : ℝ} (hw : ∀ s, 0 ≤ w s) (total : ∑ s, w s = 1)
    (h : avg w f < c) : ∃ s, 0 < w s ∧ f s < c := by
  by_contra! e
  have t : c ≤ avg w f := by
    calc
      c = ∑ s, w s * c := by rw [← sum_mul, total, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro s _
        rcases (hw s).eq_or_lt with he | hp
        · rw [← he, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (e s hp) hp.le
  exact (not_lt_of_ge t) h

/-- Rows may have different residue fields, side tests and orbit counts.
The same finite distribution is used across all rows. There are f/2 rows
per marked prime, r slots per row, and n = f r. -/
theorem select_sample [Nonempty R] {w : S → ℝ} {n r : ℕ} {t : ℝ}
    (hw : ∀ s, 0 ≤ w s) (total : ∑ s, w s = 1)
    (rowPairs : R → S → ℕ) (slots : 2 * (Fintype.card R * r) = n * count t)
    (rows : ∀ j, avg w (fun s => (r : ℝ) - 2 * rowPairs j s) < r * (1 / 1000 : ℝ)) :
    ∃ s, 0 < w s ∧ ∀ removed : ℕ, removed ≤ n / 4 →
      pairs n t ≤ (∑ j, rowPairs j s) - removed := by
  have h := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset R).Nonempty)
    (fun j _ => rows j)
  rw [← avg_sum, sum_const, card_univ, nsmul_eq_mul] at h
  obtain ⟨s, hs, cost⟩ := support_lt hw total h
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at cost
  have slot : (2 : ℝ) * (Fintype.card R * (r : ℝ)) = n * (count t : ℝ) := by
    exact_mod_cast slots
  have gain : (999 : ℝ) / 4000 * n * count t ≤ ((∑ j, rowPairs j s : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    linarith only [slot, cost]
  have enough := Nat.floor_le_of_le gain
  refine ⟨s, hs, ?_⟩
  intro removed hm
  unfold pairs
  omega

end EveryGenus37.Bounds
