import EveryGenus37.BoundsTests
import EveryGenus37.BoundsSampling
import Mathlib.Algebra.BigOperators.Field

/-! The common coset main term cancels by summing over the observed
residues. This also applies to a simultaneous two-slot observation. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq A]

def normalized (w : S → ℝ) (s : S) := w s / ∑ t, w t

def mass (w : S → ℝ) (u : S → A) (a : A) := avg w (fun s => if u s = a then 1 else 0)

omit [Fintype A] [Nonempty A] in
theorem mass_normalized (w : S → ℝ) (u : S → A) (a : A) :
    mass (normalized w) u a = mass w u a / ∑ t, w t := by
  unfold mass normalized avg
  rw [sum_div]
  exact sum_congr rfl (fun _ _ => by ring)

omit [Nonempty A] in
theorem sum_mass (w : S → ℝ) (u : S → A) :
    ∑ a, mass w u a = ∑ t, w t := by
  unfold mass avg
  rw [sum_comm]
  simp

omit [Nonempty A] in
theorem main_term_total {w : S → ℝ} {u : S → A} {B ε : ℝ}
    (h : ∀ a, |mass w u a - B| ≤ ε * B) :
    |(∑ s, w s) - Fintype.card A * B| ≤ ε * (Fintype.card A * B) := by
  have t := (abs_sum_le_sum_abs (fun a => mass w u a - B) univ).trans
    (sum_le_sum (fun a _ => h a))
  rw [sum_sub_distrib, sum_mass] at t
  simp only [sum_const, card_univ, nsmul_eq_mul] at t
  exact t.trans_eq (by ring)

theorem conditional_mass {w : S → ℝ} {u : S → A} {B : ℝ} {n : ℕ}
    (hn : 7 ≤ n) (hb : 0 < B)
    (h : ∀ a, |mass w u a - B| ≤ (1/24 : ℝ) ^ n * B) :
    0 < ∑ s, w s ∧ ∑ s, normalized w s = 1 ∧
    ∀ a, |mass (normalized w) u a - 1 / Fintype.card A| ≤
      (1 / 100000000 : ℝ) * (1 / Fintype.card A) := by
  have hp : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have ht := main_term_total h
  have hl := (abs_le.mp ht).1
  have he : (1/24 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hw : 0 < ∑ s, w s := by
    linarith only [hl, mul_lt_mul_of_pos_right he (mul_pos hp hb)]
  refine ⟨hw, ?_, fun a => ?_⟩
  · unfold normalized
    rw [← sum_div, div_self hw.ne']
  let r := (Fintype.card A : ℝ)
  have cv (x y : ℝ) (hy : 0 < y) (e : |x - y| ≤ (1 / 24 : ℝ) ^ n * y) :
      |x / y - 1| ≤ (1 / 24 : ℝ) ^ n := by
    rw [div_sub_one hy.ne', abs_div, abs_of_pos hy]
    exact (div_le_iff₀ hy).mpr e
  have small := small_error hn (cv _ B hb (h a)) (cv _ (r * B) (mul_pos hp hb) ht)
  rw [mass_normalized]
  have id : mass w u a / (∑ s, w s) - 1 / r =
      (mass w u a / B / ((∑ s, w s) / (r * B)) - 1) * (1 / r) := by
    have hr : 0 < r := hp
    field_simp
  rw [id, abs_mul, abs_of_pos (by positivity : 0 < 1 / (Fintype.card A : ℝ))]
  exact mul_le_mul_of_nonneg_right small (by positivity)

def UniformTest (w : S → ℝ) (u : S → A) (ε : ℝ) : Prop :=
  ∀ a, |mass w u a - 1 / Fintype.card A| ≤ ε * (1 / Fintype.card A)

omit [Nonempty A] in
theorem tests_of_uniform {I : Type*} {w : S → ℝ} {u : I → S → A} {ε m : ℝ}
    (size : (Fintype.card A : ℝ) = m ^ 2)
    (one : ∀ i, UniformTest w (u i) ε)
    (two : ∀ i j, i ≠ j → UniformTest w (fun s => (u i s, u j s)) ε)
    (side : I → Bool → Finset A) (hside : ∀ i b, (side i b).card = 2) :
    SideTests w (fun i b s => decide (u i s ∈ side i b)) (2 / m ^ 2) ε := by
  apply raw_to_sides side hside
  · intro i a
    have h := (abs_le.mp (one i a)).2
    rw [size] at h
    change mass w (u i) a ≤ _
    rw [add_div, div_eq_mul_one_div ε]
    linarith only [h]
  intro i j hne a b
  have h := two i j hne (a,b)
  have eq : mass w (fun s => (u i s, u j s)) (a,b) =
      avg w (fun s => atom u i a s * atom u j b s) := by
    unfold mass atom
    congr 1
    funext s
    by_cases h₁ : u i s = a <;> by_cases h₂ : u j s = b <;> simp [h₁,h₂]
  rw [eq, Fintype.card_prod, Nat.cast_mul, size, ← sq, ← one_div_pow] at h
  exact h

end EveryGenus37.Bounds
