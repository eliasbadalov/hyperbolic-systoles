import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Count SL₂ over each finite local level directly by its primitive first
row. This includes levels of arbitrary depth above divisors of M. -/

namespace EveryGenus37.Trace

open Matrix NumberField
open scoped MatrixGroups

section Primitive

variable (R : Type*) [CommRing R]

abbrev PrimRow := {a : R × R // IsCoprime a.1 a.2}

def topRow (A : SL(2, R)) : PrimRow R :=
  ⟨(A 0 0, A 0 1), A 1 1, -A 1 0, by
    have h := A.det_coe
    rw [Matrix.det_fin_two] at h
    change A 1 1 * A 0 0 + -A 1 0 * A 0 1 = 1
    linear_combination h⟩

/-- The second row of a determinant-one completion is an affine copy of R. -/
noncomputable def firstRowEquiv : SL(2, R) ≃ PrimRow R × R := by
  choose u v huv using (fun a : PrimRow R => a.property)
  let f (A : SL(2, R)) := (topRow R A, u (topRow R A) * A 1 0 + v (topRow R A) * A 1 1)
  let g (y : PrimRow R × R) : SL(2, R) :=
    ⟨!![y.1.val.1, y.1.val.2;
      y.1.val.1 * y.2 - v y.1, y.1.val.2 * y.2 + u y.1], by
        rw [Matrix.det_fin_two_of]
        linear_combination huv y.1⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro A
    have h := A.det_coe
    rw [Matrix.det_fin_two] at h
    have e := huv (topRow R A)
    change u (topRow R A) * A 0 0 + v (topRow R A) * A 0 1 = 1 at e
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · change A 0 0 * (u (topRow R A) * A 1 0 + v (topRow R A) * A 1 1) -
        v (topRow R A) = A 1 0
      linear_combination A 1 0 * e + v (topRow R A) * h
    · change A 0 1 * (u (topRow R A) * A 1 0 + v (topRow R A) * A 1 1) +
        u (topRow R A) = A 1 1
      linear_combination A 1 1 * e - u (topRow R A) * h
  · rintro ⟨a, t⟩
    apply Prod.ext
    · rfl
    · change u a * (a.val.1 * t - v a) + v a * (a.val.2 * t + u a) = t
      linear_combination t * huv a

end Primitive

section Counting

variable {R k : Type*} [CommRing R] [Field k] (f : R →+* k)

private theorem bad_iff (hu : ∀ a, f a ≠ 0 → IsUnit a) (a b : R) :
    ¬ IsCoprime a b ↔ f a = 0 ∧ f b = 0 := by
  constructor
  · intro h
    constructor
    · by_contra h₁
      obtain ⟨x, hx⟩ := isUnit_iff_exists_inv'.mp (hu _ h₁)
      exact h ⟨x, 0, by rw [zero_mul, add_zero, hx]⟩
    · by_contra h₂
      obtain ⟨x, hx⟩ := isUnit_iff_exists_inv'.mp (hu _ h₂)
      exact h ⟨0, x, by rw [zero_mul, zero_add, hx]⟩
  · rintro ⟨ha, hb⟩ h
    exact not_isCoprime_zero_zero (by simpa only [ha, hb] using h.map f)

theorem card_sl_residue [Finite R] [Finite k] (hf : Function.Surjective f)
    (hu : ∀ a, f a ≠ 0 → IsUnit a) (s : ℕ) (hs : Nat.card R = s * Nat.card k) :
    Nat.card (SL(2, R)) = (Nat.card R ^ 2 - s ^ 2) * Nat.card R := by
  classical
  let p (a : R × R) := IsCoprime a.1 a.2
  let K := f.toAddMonoidHom.ker
  let e : {a : R × R // ¬p a} ≃ K × K :=
    { toFun := fun a =>
        ⟨⟨a.val.1, ((bad_iff f hu _ _).mp a.property).1⟩,
          ⟨a.val.2, ((bad_iff f hu _ _).mp a.property).2⟩⟩
      invFun := fun a => ⟨(a.1.val, a.2.val), (bad_iff f hu _ _).mpr
        ⟨a.1.property, a.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hk : Nat.card K = s := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := k))
    exact (AddSubgroup.card_ker_mul_card_of_surjective
      (f := f.toAddMonoidHom) hf).trans hs
  have h := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum, Nat.card_congr e, Nat.card_prod, hk, Nat.card_prod] at h
  rw [Nat.card_congr (firstRowEquiv R), Nat.card_prod, sq, sq, ← h, Nat.add_sub_cancel]

end Counting

/-- The arithmetic index at a single depth. The zero level is absent. -/
def slot (Q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => Q ^ (3 * n + 1) * (Q ^ 2 - 1)

local instance integersInfinite {F : Type*} [Field F] [NumberField F] : Infinite (𝓞 F) :=
  Infinite.of_injective (fun a : ℕ => (a : 𝓞 F)) Nat.cast_injective

theorem card_sl_power {F : Type*} [Field F] [NumberField F]
    (P : Ideal (𝓞 F)) [P.IsMaximal] (n : ℕ) :
    Nat.card (SL(2, (𝓞 F) ⧸ (P ^ (n + 1)))) = slot (Ideal.absNorm P) (n + 1) := by
  let := Ideal.Quotient.field P
  have hQ : Nat.card ((𝓞 F) ⧸ P) = Ideal.absNorm P := rfl
  have hR : Nat.card ((𝓞 F) ⧸ (P ^ (n + 1))) = Ideal.absNorm P ^ n * Nat.card ((𝓞 F) ⧸ P) := by
    change Ideal.absNorm (P ^ (n + 1)) = _
    rw [map_pow, pow_succ, hQ]
  have hP : P ^ (n + 1) ≤ P := Ideal.pow_le_self (Nat.succ_ne_zero n)
  let f := Ideal.Quotient.factor hP
  have hu (a) : f a ≠ 0 → IsUnit a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.isUnit_mk_pow_iff_notMem P (Nat.succ_ne_zero n)]
    exact Ideal.Quotient.eq_zero_iff_mem.not.mp
  have hn : P ≠ ⊥ := NeZero.ne P
  have : Finite ((𝓞 F) ⧸ (P ^ (n + 1))) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero _ hn)
  have : Finite ((𝓞 F) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hn
  rw [card_sl_residue f (Ideal.Quotient.factor_surjective hP) hu _ hR, hR, hQ, slot]
  have e (a b : ℕ) : a * b - a = a * (b - 1) := by rw [Nat.mul_sub, mul_one]
  rw [mul_pow, e, pow_add, mul_comm 3 n, pow_mul]
  ring

end EveryGenus37.Trace
