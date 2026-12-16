import EveryGenus37.BoundsMoments
import EveryGenus37.BoundsSampling

/-! The expected number of unmatched slots in a marked row. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset Real

variable {S I O : Type*} [Fintype S] [Fintype I] [Fintype O]

def allowance (r m ε : ℝ) := 2 * √r / m * √(1 + ε) + 4 * r / m ^ 2 * √ε

theorem orbit_allowance {w : S → ℝ} {hit : I → Bool → S → Bool} {m ε : ℝ}
    (hw : ∀ s, 0 ≤ w s) (total : ∑ s, w s = 1)
    (hm : 0 < m) (he : 0 ≤ ε) (h : SideTests w hit (2 / m ^ 2) ε) :
    avg w (fun s => |∑ i, imbalance hit i s|) ≤ allowance (Fintype.card I) m ε := by
  let r := (Fintype.card I : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  apply le_of_sq_le_sq _ (by unfold allowance; positivity)
  apply (orbit_moment hw total he h).trans
  let A := 2 * √r / m * √(1 + ε)
  let B := 4 * r / m ^ 2 * √ε
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have e : A ^ 2 + B ^ 2 =
      r * (2 * (1 + ε) * (2 / m ^ 2)) + r ^ 2 * (4 * ε * (2 / m ^ 2) ^ 2) := by
    unfold A B
    simp only [mul_pow, div_pow, sq_sqrt hr, sq_sqrt he, sq_sqrt (by positivity : 0 ≤ 1 + ε)]
    ring
  change _ ≤ (A + B) ^ 2
  exact e ▸ (show A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 by nlinarith [mul_nonneg ha hb])

theorem allowance_sum {m ε r Q : ℝ} (hr : 0 < r) (hm : 0 < m) :
    r * ((1 + ε) / Q) + m ^ 2 / 4 * allowance r m ε =
      r * (m / (2 * √r) * √(1 + ε) + √ε + (1 + ε) / Q) := by
  have h : r / √r = √r := by
    apply (div_eq_iff (sqrt_pos_of_pos hr).ne').mpr
    exact (mul_self_sqrt hr.le).symm
  unfold allowance
  calc
    _ = r * ((1 + ε) / Q) + m / 2 * √r * √(1 + ε) + r * √ε := by
      field_simp
      ring
    _ = r * ((1 + ε) / Q) + m / 2 * (r / √r) * √(1 + ε) + r * √ε := by rw [h]
    _ = _ := by ring

def hits (hit : I → Bool → S → Bool) (b : Bool) (s : S) : ℕ :=
  #{i | hit i b s}

def matched (hit : O → I → Bool → S → Bool) (s : S) : ℕ :=
  ∑ o, min (hits (hit o) true s) (hits (hit o) false s)

omit [Fintype S] in
theorem cast_hits (hit : I → Bool → S → Bool) (b : Bool) (s : S) :
    (hits hit b s : ℝ) = ∑ i, flag (hit i b s) := by
  simp [hits, flag]

omit [Fintype S] in
theorem unmatched_identity (hit : O → I → Bool → S → Bool) (bad : I → S → Bool)
    (partition : ∀ i s, flag (bad i s) +
      ∑ o, (flag (hit o i true s) + flag (hit o i false s)) = 1) (s : S) :
    (Fintype.card I : ℝ) - 2 * matched hit s =
      (∑ i, flag (bad i s)) + ∑ o, |∑ i, imbalance (hit o) i s| := by
  have all := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => partition i s)
  rw [sum_add_distrib, sum_comm (s := (univ : Finset I)) (t := (univ : Finset O)),
    sum_const, card_univ, nsmul_eq_mul, mul_one] at all
  rw [← all, add_sub_assoc]
  congr 1
  unfold matched
  rw [Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro o _
  simp only [imbalance, sum_add_distrib, sum_sub_distrib, Nat.cast_min, cast_hits]
  generalize (∑ i, flag (hit o i true s)) = x
  generalize (∑ i, flag (hit o i false s)) = y
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem expected_unmatched {w : S → ℝ} {hit : O → I → Bool → S → Bool}
    {bad : I → S → Bool} {m ε Q : ℝ}
    (hw : ∀ s, 0 ≤ w s) (total : ∑ s, w s = 1)
    (hr : 0 < (Fintype.card I : ℝ)) (hm : 0 < m) (he : 0 ≤ ε)
    (ho : (Fintype.card O : ℝ) ≤ m ^ 2 / 4)
    (partition : ∀ i s, flag (bad i s) +
      ∑ o, (flag (hit o i true s) + flag (hit o i false s)) = 1)
    (units : ∀ i, avg w (fun s => flag (bad i s)) ≤ (1 + ε) / Q)
    (tests : ∀ o, SideTests w (hit o) (2 / m ^ 2) ε) :
    avg w (fun s => (Fintype.card I : ℝ) - 2 * matched hit s) ≤
      Fintype.card I * (m / (2 * √(Fintype.card I : ℝ)) * √(1 + ε) + √ε + (1 + ε) / Q) := by
  simp_rw [unmatched_identity hit bad partition]
  rw [avg_add, avg_sum, avg_sum, ← allowance_sum hr hm]
  have a := sum_le_sum (s := univ) (fun i _ => units i)
  have b := sum_le_sum (s := univ) (fun o _ => orbit_allowance hw total hm he (tests o))
  rw [sum_const, card_univ, nsmul_eq_mul] at a b
  exact add_le_add a (b.trans (mul_le_mul_of_nonneg_right ho (by unfold allowance; positivity)))

end EveryGenus37.Bounds
