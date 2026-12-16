import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! Quaternion algebras with i² = a, j² = b and ij = −ji.
The coefficient ring need not be a field. -/
noncomputable section
namespace Density.Quat
open QuaternionAlgebra

abbrev Q {R : Type} [CommRing R] (a b : R) := QuaternionAlgebra R a 0 b

variable {R S : Type} [CommRing R] [CommRing S] {a b : R}

def nrd (x : Q a b) : R := (x * star x).re

theorem nrd_eq (x : Q a b) :
    nrd x = x.re^2 - a*x.imI^2 - b*x.imJ^2 + a*b*x.imK^2 := by
  simp [nrd]
  ring

theorem mul_conj (x : Q a b) : x * star x = algebraMap R (Q a b) (nrd x) :=
  x.mul_star_eq_coe

theorem conj_mul (x : Q a b) : star x * x = algebraMap R (Q a b) (nrd x) := by
  rw [star_comm_self',mul_conj]

theorem nrd_mul (x y : Q a b) : nrd (x*y) = nrd x * nrd y := by
  apply QuaternionAlgebra.coe_injective (c₁ := a) (c₂ := 0) (c₃ := b)
  change algebraMap R (Q a b) (nrd (x*y)) = algebraMap R (Q a b) (nrd x * nrd y)
  rw [← mul_conj, star_mul, mul_assoc, ← mul_assoc y, mul_conj,
    ← mul_assoc, ← Algebra.commutes, mul_assoc, mul_conj, mul_comm (nrd x), map_mul]

theorem charpoly (x : Q a b) :
    x^2 - algebraMap R (Q a b) (2*x.re) * x + algebraMap R (Q a b) (nrd x) = 0 := by
  have he : algebraMap R (Q a b) (2*x.re) = x + star x := by
    rw [QuaternionAlgebra.self_add_star',zero_mul,add_zero]
    rfl
  rw [he, add_mul, pow_two, ← conj_mul, ← sub_sub, sub_self, zero_sub, neg_add_cancel]

theorem unit_of_nrd {F : Type} [Field F] {u v : F} (x : Q u v) (h : nrd x ≠ 0) :
    IsUnit x := by
  let z := algebraMap F (Q u v) (nrd x)⁻¹ * star x
  refine ⟨⟨x,z,?_,?_⟩,rfl⟩
  · unfold z
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, mul_conj, ← map_mul, inv_mul_cancel₀ h,
      map_one]
  · unfold z
    rw [mul_assoc, conj_mul, ← map_mul, inv_mul_cancel₀ h, map_one]

def changeRing (f : R →+* S) (a b : R) : Q a b →+* Q (f a) (f b) where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem nrd_change (f : R →+* S) (x : Q a b) :
    nrd (changeRing f a b x) = f (nrd x) := by
  simp [nrd_eq, changeRing]

theorem change_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (changeRing f a b) := by
  intro x y he
  exact QuaternionAlgebra.ext (hf (congrArg QuaternionAlgebra.re he))
    (hf (congrArg QuaternionAlgebra.imI he)) (hf (congrArg QuaternionAlgebra.imJ he))
    (hf (congrArg QuaternionAlgebra.imK he))

end Density.Quat
