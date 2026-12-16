import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace Density.Fourier

variable {R : Type} [CommRing R] (ψ : AddChar R ℂ)

def radical : Ideal R where
  carrier := {z | ψ.mulShift z = 0}
  zero_mem' := ψ.mulShift_zero
  add_mem' := by
    intro x y hx hy
    change ψ.mulShift x = 1 at hx
    change ψ.mulShift y = 1 at hy
    change ψ.mulShift (x+y) = 1
    rw [← AddChar.mulShift_mul,hx,hy,one_mul]
  smul_mem' := by
    intro x y hy
    change ψ.mulShift y = 0 at hy
    change ψ.mulShift (x*y) = 0
    rw [mul_comm,← AddChar.mulShift_mulShift,hy]
    ext
    rfl

variable [Fintype R]

def quadratic (c : R) : ℂ := ∑ x, ψ (c*x^2)

theorem correlation (c : R) :
    quadratic ψ c * conj (quadratic ψ c) =
      ∑ d, ψ (c*d^2) * ∑ y, ψ.mulShift (2*c*d) y := by
  unfold quadratic
  rw [map_sum,mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm (f := fun d y => ψ (c*d^2) * ψ.mulShift (2*c*d) y)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun d => ?_
  rw [Equiv.coe_addRight,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    AddChar.mulShift_apply,← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem quadratic_le (c : R) :
    ‖quadratic ψ c‖^2 ≤ (Fintype.card R : ℝ) *
      (Nat.card {d : R // 2*c*d ∈ radical ψ} : ℝ) := by
  have hnorm : ‖quadratic ψ c‖^2 = ‖quadratic ψ c * conj (quadratic ψ c)‖ := by
    rw [norm_mul,Complex.norm_conj,pow_two]
  rw [hnorm,correlation]
  refine (norm_sum_le _ _).trans ?_
  have he (d : R) : ‖ψ (c*d^2) * ∑ y, ψ.mulShift (2*c*d) y‖ =
      if 2*c*d ∈ radical ψ then (Fintype.card R : ℝ) else 0 := by
    rw [norm_mul,AddChar.norm_apply,one_mul,AddChar.sum_eq_ite]
    by_cases h : 2*c*d ∈ radical ψ
    · rw [ite_eq_left h,ite_eq_left (show ψ.mulShift (2*c*d) = 0 from h),Complex.norm_natCast]
    · rw [ite_eq_right h,ite_eq_right (show ψ.mulShift (2*c*d) ≠ 0 from h),norm_zero]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,
    Fintype.card_subtype,mul_comm]
  
end Density.Fourier
