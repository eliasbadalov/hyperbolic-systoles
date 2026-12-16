import EveryGenus37.TraceQuatLift
import EveryGenus37.TraceIndexLocal

/-! Iteration of the norm-one lifting argument at all odd prime powers. -/

namespace EveryGenus37.Trace

open Density.Quat NumberField

variable {R : Type} [CommRing R]

noncomputable def localCard (I : Ideal R) (b : R) : ℕ :=
  Nat.card (Ones (-1 : R ⧸ I) (Ideal.Quotient.mk I b))

noncomputable def orderCard (P : Ideal R) (b : R) (m : ℕ) : ℕ := localCard (P ^ m) b

theorem orderCard_zero (P : Ideal R) (b : R) : orderCard P b 0 = 1 := by
  unfold orderCard
  rw [pow_zero, Ideal.one_eq_top, localCard]
  exact Nat.card_unique

theorem step_zero (P : Ideal R) (m : ℕ)
    (x : R ⧸ (P ^ (m + 2)))
    (hx : Ideal.Quotient.factor (Ideal.pow_le_pow_right
      (Nat.le_succ (m + 1)) : P ^ (m + 2) ≤ P ^ (m + 1)) x = 0) :
    x ^ 2 = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, sq]
  have h := Ideal.mul_mem_mul hx hx
  rw [← pow_add] at h
  exact Ideal.pow_le_pow_right (by omega : m + 2 ≤ m + 1 + (m + 1)) h

variable {F : Type} [Field F] [NumberField F]

attribute [local instance] integersInfinite

theorem orderCard_step (P : Ideal (𝓞 F)) [P.IsMaximal] (h₂ : (2 : 𝓞 F) ∉ P)
    (b : 𝓞 F) (m : ℕ) :
    orderCard P b (m + 2) = Ideal.absNorm P ^ 3 * orderCard P b (m + 1) := by
  have hp : P ^ (m + 2) ≤ P ^ (m + 1) := Ideal.pow_le_pow_right (Nat.le_succ _)
  let f := Ideal.Quotient.factor hp
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hp
  have hK : Nat.card f.toAddMonoidHom.ker = Ideal.absNorm P := by
    have hn : 0 < Nat.card ((𝓞 F) ⧸ (P ^ (m + 1))) := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hn
    rw [AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom) hf]
    change Ideal.absNorm (P ^ (m + 2)) = Ideal.absNorm P * Ideal.absNorm (P ^ (m + 1))
    rw [pow_succ' P (m + 1), map_mul]
  have hu : IsUnit (2 : (𝓞 F) ⧸ (P ^ (m + 2))) := by
    have h := Ideal.Quotient.isUnit_mk_pow_of_notMem P (n := m + 2) h₂
    rwa [map_ofNat] at h
  unfold orderCard localCard
  rw [card_lift f _ _ hu hf (step_zero P m), hK, map_neg, map_one]
  rfl

theorem orderCard_formula (P : Ideal (𝓞 F)) [P.IsMaximal] (h₂ : (2 : 𝓞 F) ∉ P)
    (b : 𝓞 F) (m : ℕ) :
    orderCard P b (m + 1) = Ideal.absNorm P ^ (3 * m) *
      Nat.card (Ones (-1 : (𝓞 F) ⧸ P) (Ideal.Quotient.mk P b)) := by
  induction m with
  | zero => rw [orderCard, Nat.zero_add, pow_one, localCard, mul_zero, pow_zero, one_mul]
  | succ m ih =>
    rw [orderCard_step P h₂ b m, ih, ← mul_assoc, ← pow_add,
      show 3 * (m + 1) = 3 + 3 * m by omega]

end EveryGenus37.Trace
