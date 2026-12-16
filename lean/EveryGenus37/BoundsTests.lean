import EveryGenus37.BoundsMoments

/-! Passing from individual residue tests to the two-element signed sides.
No independence assumption is used. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset

variable {S I A : Type*} [Fintype S]

def atom [DecidableEq A] (u : I → S → A) (i : I) (a : A) (s : S) : ℝ :=
  if u i s = a then 1 else 0

theorem avg_restrict (w : S → ℝ) (T : Finset A) (f : A → S → ℝ) :
    avg w (fun s => ∑ a ∈ T, f a s) = ∑ a ∈ T, avg w (f a) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

variable [DecidableEq A] {w : S → ℝ} {u : I → S → A} {m ε : ℝ}

theorem subset_cost
    (one : ∀ i a, avg w (atom u i a) ≤ (1 + ε) / m ^ 2)
    (i : I) (T : Finset A) :
    avg w (fun s => flag (decide (u i s ∈ T))) ≤ T.card * ((1 + ε) / m ^ 2) := by
  have h : (fun s => flag (decide (u i s ∈ T))) =
      (fun s => ∑ a ∈ T, atom u i a s) := by
    funext s
    simp [atom, flag]
  rw [h, avg_restrict]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := T) (fun a _ => one i a)

theorem raw_to_sides (side : I → Bool → Finset A)
    (size : ∀ i b, (side i b).card = 2)
    (one : ∀ i a, avg w (atom u i a) ≤ (1 + ε) / m ^ 2)
    (two : ∀ i j, i ≠ j → ∀ a b,
      |avg w (fun s => atom u i a s * atom u j b s) - (1 / m ^ 2) ^ 2| ≤
        ε * (1 / m ^ 2) ^ 2) :
    SideTests w (fun i b s => decide (u i s ∈ side i b)) (2 / m ^ 2) ε := by
  constructor
  · intro i b
    apply (subset_cost one i (side i b)).trans
    rw [size, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  intro i j hij b c
  let z (a d : A) := avg w (fun s => atom u i a s * atom u j d s)
  have h : avg w (fun s =>
        flag (decide (u i s ∈ side i b)) * flag (decide (u j s ∈ side j c))) =
      ∑ a ∈ side i b, ∑ d ∈ side j c, z a d := by
    unfold z
    simp_rw [← avg_restrict]
    congr 1
    funext s
    simp only [← mul_sum, ← sum_mul]
    simp [atom, flag]
  rw [h]
  have eq : (∑ _a ∈ side i b, ∑ _d ∈ side j c, (1 / m ^ 2) ^ 2) = (2 / m ^ 2) ^ 2 := by
    simp only [sum_const, nsmul_eq_mul, size, Nat.cast_ofNat]
    ring
  rw [← eq, ← sum_sub_distrib]
  have step (a : A) :
      |(∑ d ∈ side j c, z a d) - ∑ _d ∈ side j c, (1 / m ^ 2) ^ 2| ≤
        ∑ _d ∈ side j c, ε * (1 / m ^ 2) ^ 2 := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => two i j hij a d)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun a _ => step a).trans
  simp only [sum_const, nsmul_eq_mul, size, Nat.cast_ofNat]
  exact le_of_eq (by ring)

end EveryGenus37.Bounds
