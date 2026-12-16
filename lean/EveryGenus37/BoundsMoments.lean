import EveryGenus37.Bounds
import Mathlib.Analysis.Real.Sqrt

/-! Weighted finite sampling. Only marginal side probabilities and
distinct-slot joint side probabilities enter the second moment. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset Real

variable {S I : Type*} [Fintype S] [Fintype I]

def avg (w f : S → ℝ) : ℝ := ∑ s, w s * f s
def flag (b : Bool) : ℝ := if b then 1 else 0

theorem avg_mono {w f g : S → ℝ} (hw : ∀ s, 0 ≤ w s) (h : ∀ s, f s ≤ g s) :
    avg w f ≤ avg w g := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hw s)

theorem avg_sum (w : S → ℝ) (f : I → S → ℝ) :
    avg w (fun s => ∑ i, f i s) = ∑ i, avg w (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_add (w f g : S → ℝ) :
    avg w (fun s => f s + g s) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_abs_sq {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (total : ∑ s, w s = 1) (f : S → ℝ) :
    avg w (fun s => |f s|) ^ 2 ≤ avg w (fun s => f s ^ 2) := by
  let a := avg w (fun s => |f s|)
  have h : 0 ≤ ∑ s, (w s * f s ^ 2 - 2 * a * (w s * |f s|) + w s * a ^ 2) := by
    apply sum_nonneg
    intro s _
    have v := mul_nonneg (hw s) (sq_nonneg (|f s| - a))
    rw [sub_sq, sq_abs] at v
    linarith only [v]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, total] at h
  change 0 ≤ avg w (fun s => f s ^ 2) - 2 * a * a + 1 * a ^ 2 at h
  change a ^ 2 ≤ _
  linarith only [h]

theorem second_moment {w : S → ℝ} (d : I → S → ℝ) {D C : ℝ} (hc : 0 ≤ C)
    (diag : ∀ i, avg w (fun s => d i s ^ 2) ≤ D)
    (cross : ∀ i j, i ≠ j → avg w (fun s => d i s * d j s) ≤ C) :
    avg w (fun s => (∑ i, d i s) ^ 2) ≤
      (Fintype.card I : ℝ) * D + (Fintype.card I : ℝ) ^ 2 * C := by
  classical
  have row (i : I) :
      ∑ j, avg w (fun s => d i s * d j s) ≤ D + Fintype.card I * C := by
    calc
      _ ≤ ∑ j, ((if i = j then D else 0) + C) := by
        apply sum_le_sum
        intro j _
        by_cases e : i = j
        · subst j
          rw [ite_eq_left rfl]
          simpa only [sq] using (diag i).trans (le_add_of_nonneg_right hc)
        · rw [ite_eq_right e, zero_add]
          exact cross i j e
      _ = _ := by simp [sum_add_distrib]
  have h := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  simp only [sq, sum_mul, mul_sum]
  rw [avg_sum]
  simp_rw [avg_sum]
  rw [sum_comm]
  linarith only [h]

def imbalance (hit : I → Bool → S → Bool) (i : I) (s : S) :=
  flag (hit i true s) - flag (hit i false s)

def SideTests (w : S → ℝ) (hit : I → Bool → S → Bool) (p ε : ℝ) : Prop :=
  (∀ i b, avg w (fun s => flag (hit i b s)) ≤ (1 + ε) * p) ∧
  ∀ i j, i ≠ j → ∀ b c,
    |avg w (fun s => flag (hit i b s) * flag (hit j c s)) - p ^ 2| ≤ ε * p ^ 2

theorem orbit_moment {w : S → ℝ} {hit : I → Bool → S → Bool} {p ε : ℝ}
    (hw : ∀ s, 0 ≤ w s) (total : ∑ s, w s = 1) (he : 0 ≤ ε)
    (h : SideTests w hit p ε) :
    avg w (fun s => |∑ i, imbalance hit i s|) ^ 2 ≤
      Fintype.card I * (2 * (1 + ε) * p) + (Fintype.card I : ℝ) ^ 2 * (4 * ε * p ^ 2) := by
  apply (avg_abs_sq hw total _).trans
  apply second_moment (imbalance hit) (by positivity)
  · intro i
    have e (s : S) : imbalance hit i s ^ 2 ≤ flag (hit i true s) + flag (hit i false s) := by
      unfold imbalance
      cases hit i true s <;> cases hit i false s <;> norm_num [flag]
    apply (avg_mono hw e).trans
    rw [avg_add]
    linarith only [h.1 i true, h.1 i false]
  · intro i j hij
    let z (b c : Bool) := avg w (fun s => flag (hit i b s) * flag (hit j c s))
    have eq : avg w (fun s => imbalance hit i s * imbalance hit j s) =
        z true true - z true false - z false true + z false false := by
      unfold z avg imbalance
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    have hz (b c : Bool) := abs_le.mp (h.2 i j hij b c)
    rw [eq]
    unfold z
    linarith only [(hz true true).2, (hz false false).2, (hz true false).1, (hz false true).1]

end EveryGenus37.Bounds
