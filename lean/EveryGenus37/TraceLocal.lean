import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Signed levels and the cancellation of two negative slots of one marked row. -/

namespace EveryGenus37.Trace

variable {R : Type*} [CommRing R]

/-- For a central sign η and determinant one, the linear term in the
determinant expansion equals a signed quadratic term. -/
theorem trace_identity {A : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1)
    {η : R} (hη : η ^ 2 = 1) :
    A.trace - 2 * η = -η * (A - η • 1).det := by
  rw [Matrix.det_fin_two] at hA
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, ite_true, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ite_false,
    mul_one, mul_zero, sub_zero]
  linear_combination η * hA + (η - A 0 0 - A 1 1) * hη

theorem trace_mem_double_level (I : Ideal R) (m : ℕ)
    {A : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) {η : R} (hη : η ^ 2 = 1)
    (hlevel : ∀ i j, (A - η • 1) i j ∈ I ^ m) :
    A.trace - 2 * η ∈ I ^ (2 * m) := by
  rw [trace_identity hA hη, Matrix.det_fin_two, two_mul, pow_add]
  exact Ideal.mul_mem_left _ _ (Submodule.sub_mem _
    (Ideal.mul_mem_mul (hlevel 0 0) (hlevel 1 1))
    (Ideal.mul_mem_mul (hlevel 0 1) (hlevel 1 0)))

theorem trace_dvd_square (q : R) {A : Matrix (Fin 2) (Fin 2) R}
    (hA : A.det = 1) {η : R} (hη : η ^ 2 = 1)
    (hlevel : ∀ i j, q ∣ (A - η • 1) i j) :
    q ^ 2 ∣ A.trace - 2 * η := by
  have h := trace_mem_double_level (Ideal.span {q}) 1 hA hη
    (fun i j => by rw [pow_one, Ideal.mem_span_singleton]; exact hlevel i j)
  rwa [mul_one, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h

/-- A deletion at another row multiplies the paired residues by the same
factor c. The signs in each side of the orbit are independent. -/
theorem paired_squares (I : Ideal R) {u v i : R ⧸ I} (hi : i ^ 2 = -1)
    (hv : v = i * u ∨ v = -(i * u)) {a b c : R}
    (ha : Ideal.Quotient.mk I a = u) (hb : Ideal.Quotient.mk I b = v) :
    (c * a) ^ 2 + (c * b) ^ 2 ∈ I := by
  have e : v ^ 2 = -(u ^ 2) := by
    rcases hv with e | e <;> rw [e] <;> simp [mul_pow, hi]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_pow,
    map_mul, map_mul, ha, hb, mul_pow, mul_pow, e]
  ring

/-- The numerator after putting the two negative trace terms over a common
denominator. The two constant terms cancel modulo the doubled level. -/
theorem negative_numerator {q z w u v : R}
    (hz : q ^ 2 ∣ z + 2) (hw : q ^ 2 ∣ w + 2) (hpair : q ^ 2 ∣ u ^ 2 + v ^ 2) :
    q ^ 2 ∣ (z - 2) * v ^ 2 + (w - 2) * u ^ 2 := by
  rw [show (z - 2) * v ^ 2 + (w - 2) * u ^ 2 =
      (z + 2) * v ^ 2 + (w + 2) * u ^ 2 - 4 * (u ^ 2 + v ^ 2) by ring]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_left hw _))
    (dvd_mul_of_dvd_right hpair _)

section LocalFractions

variable {E : Type*} [Field E] (ι : R →+* E)

/-- All positive slots, including at deeper levels dividing M, are integral
separately. The parameter q is the entire denominator in this local ring. -/
theorem positive_integral {q : R} (hq : ι q ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1)
    (hlevel : ∀ i j, q ∣ (A - 1) i j) :
    ∃ y : R, (ι A.trace - 2) / ι q ^ 2 = ι y := by
  have h : q ^ 2 ∣ A.trace - 2 := by
    simpa using trace_dvd_square q hA (show (1 : R) ^ 2 = 1 by simp)
      (fun i j => by simpa using hlevel i j)
  obtain ⟨y, hy⟩ := h
  refine ⟨y, ?_⟩
  have he := congrArg ι hy
  rw [map_sub, map_ofNat, map_mul, map_pow] at he
  rw [div_eq_iff (pow_ne_zero 2 hq), he, mul_comm]

/-- In a local ring, a pair contributes an integral element of the fraction
field even when neither negative term is integral individually. -/
theorem negative_integral {q u v : R} (hq : ι q ≠ 0) (hu : IsUnit u) (hv : IsUnit v)
    {A B : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) (hB : B.det = 1)
    (hlevelA : ∀ i j, q ∣ (A + 1) i j) (hlevelB : ∀ i j, q ∣ (B + 1) i j)
    (hpair : q ^ 2 ∣ u ^ 2 + v ^ 2) :
    ∃ y : R, (ι A.trace - 2) / ι (q * u) ^ 2 + (ι B.trace - 2) / ι (q * v) ^ 2 = ι y := by
  have ha : q ^ 2 ∣ A.trace + 2 := by
    simpa using trace_dvd_square q hA (show (-1 : R) ^ 2 = 1 by simp)
      (fun i j => by simpa using hlevelA i j)
  have hb : q ^ 2 ∣ B.trace + 2 := by
    simpa using trace_dvd_square q hB (show (-1 : R) ^ 2 = 1 by simp)
      (fun i j => by simpa using hlevelB i j)
  have hn := (((hu.mul hv).pow 2).mul_right_dvd).mpr (negative_numerator ha hb hpair)
  obtain ⟨y, hy⟩ := hn
  refine ⟨y, ?_⟩
  have he := congrArg ι hy
  simp only [map_add, map_sub, map_mul, map_ofNat, map_pow] at he
  have hu' := (hu.map ι).ne_zero
  have hv' := (hv.map ι).ne_zero
  rw [map_mul, map_mul]
  field_simp
  linear_combination he

end LocalFractions

end EveryGenus37.Trace
