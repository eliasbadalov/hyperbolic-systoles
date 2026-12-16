import Density.QUnits
import Mathlib.Tactic.FieldSimp
import Mathlib.SetTheory.Cardinal.Finite

/-! Odd residue fields where the parameter of the order vanishes. -/

namespace EveryGenus37.Trace

open Density.Quat

variable (k : Type) [Field k]

abbrev Circle := {x : k × k // x.1 ^ 2 + x.2 ^ 2 = 1}
abbrev BadSlope := {t : k // 1 + t ^ 2 = 0}

private theorem slope_identity {x y : k} (hx : 1 + x ≠ 0) (he : x ^ 2 + y ^ 2 = 1) :
    (1 + (y / (1 + x)) ^ 2) * (1 + x) = 2 := by
  field_simp
  linear_combination he

/-- Projection from (-1,0). Exactly the two isotropic slopes are lost
if -1 is a square, and no slope is lost otherwise. -/
def slopes (h₂ : (2 : k) ≠ 0) :
    {u : Circle k // 1 + u.val.1 ≠ 0} ≃ {t : k // ¬ (1 + t ^ 2 = 0)} := by
  let f (u : {u : Circle k // 1 + u.val.1 ≠ 0}) : {t : k // ¬ (1 + t ^ 2 = 0)} :=
    ⟨u.val.val.2 / (1 + u.val.val.1), fun h =>
      h₂ ((slope_identity k u.property u.val.property).symm.trans (by rw [h, zero_mul]))⟩
  let g (t : {t : k // ¬ (1 + t ^ 2 = 0)}) : {u : Circle k // 1 + u.val.1 ≠ 0} := by
    have ht := t.property
    refine ⟨⟨(2 / (1 + t.val ^ 2) - 1, 2 * t.val / (1 + t.val ^ 2)), ?_⟩, ?_⟩
    · dsimp only
      field_simp
      ring
    · dsimp only
      rw [← add_sub_assoc, add_sub_cancel_left]
      exact div_ne_zero h₂ ht
  refine ⟨f, g, ?_, ?_⟩
  · intro u
    have he := slope_identity k u.property u.val.property
    have hx := u.property
    have ht := (f u).property
    have h : 2 / (1 + (f u).val ^ 2) = 1 + u.val.val.1 := by
      rw [div_eq_iff ht, mul_comm]
      exact he.symm
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change 2 / (1 + (f u).val ^ 2) - 1 = _
      rw [h, add_sub_cancel_left]
    · change 2 * (f u).val / (1 + (f u).val ^ 2) = _
      rw [mul_comm, mul_div_assoc, h]
      exact div_mul_cancel₀ _ hx
  · intro t
    have ht := t.property
    apply Subtype.ext
    change 2 * t.val / (1 + t.val ^ 2) / (1 + (2 / (1 + t.val ^ 2) - 1)) = t.val
    rw [← add_sub_assoc, add_sub_cancel_left]
    field_simp

theorem bad_slope_count (h₂ : (2 : k) ≠ 0) :
    Nat.card (BadSlope k) = 0 ∨ Nat.card (BadSlope k) = 2 := by
  cases isEmpty_or_nonempty (BadSlope k) with
  | inl h => exact Or.inl Nat.card_of_isEmpty
  | inr h =>
    obtain ⟨r⟩ := h
    right
    rw [Nat.card_eq_two_iff' r]
    refine ⟨⟨-r.val, by rw [neg_sq]; exact r.property⟩, ?_, ?_⟩
    · intro he
      have hz : -r.val = r.val := congrArg Subtype.val he
      have hr : r.val = 0 := (mul_eq_zero.mp (show 2 * r.val = 0 by
        rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hz)).resolve_left h₂
      have e := r.property
      rw [hr, zero_pow (by decide : 2 ≠ 0), add_zero] at e
      exact one_ne_zero e
    · intro t ht
      have e : t.val ^ 2 = r.val ^ 2 := add_left_cancel (t.property.trans r.property.symm)
      exact Subtype.ext ((sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
        (fun he => ht (Subtype.ext he)))

theorem circle_count [Finite k] (h₂ : (2 : k) ≠ 0) :
    Nat.card (Circle k) = Nat.card k - 1 ∨ Nat.card (Circle k) = Nat.card k + 1 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun u : Circle k => 1 + u.val.1 ≠ 0))
  have hv := Nat.card_congr (Equiv.sumCompl (fun t : k => 1 + t ^ 2 = 0))
  have hone : Nat.card {u : Circle k // ¬(1 + u.val.1 ≠ 0)} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨(-1, 0), by simp⟩, by simp⟩, ?_⟩
    intro u
    have e := not_not.mp u.property
    have hx : u.val.val.1 = -1 := eq_neg_of_add_eq_zero_right e
    have hy := u.val.property
    rw [hx, neg_sq, one_pow, add_eq_left] at hy
    exact Subtype.ext (Subtype.ext (Prod.ext hx (eq_zero_of_pow_eq_zero hy)))
  rw [Nat.card_sum, Nat.card_congr (slopes k h₂), hone] at h
  rw [Nat.card_sum] at hv
  have htotal : Nat.card (BadSlope k) + Nat.card (Circle k) = Nat.card k + 1 := by
    rw [← h, ← add_assoc, ← hv]
  rcases bad_slope_count k h₂ with he | he <;> omega

def flat_equiv : Ones (-1 : k) 0 ≃ Circle k × k × k where
  toFun x := ⟨⟨(x.val.re, x.val.imI), by simpa [nrd_eq] using norm_one x⟩, x.val.imJ, x.val.imK⟩
  invFun x := ⟨⟨x.1.val.1, x.1.val.2, x.2.1, x.2.2⟩, mem_ones (by
    simpa [nrd_eq] using x.1.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem flat_card [Finite k] (h₂ : (2 : k) ≠ 0) :
    Nat.card (Ones (-1 : k) 0) = Nat.card k ^ 2 * (Nat.card k - 1) ∨
    Nat.card (Ones (-1 : k) 0) = Nat.card k ^ 2 * (Nat.card k + 1) := by
  rw [Nat.card_congr (flat_equiv k), Nat.card_prod, Nat.card_prod, ← sq, mul_comm]
  rcases circle_count k h₂ with he | he <;> simp [he]

end EveryGenus37.Trace
