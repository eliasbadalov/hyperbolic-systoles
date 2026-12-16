import Density.Tower
import Mathlib.Data.Nat.Factorization.Induction

open NumberField Module
open scoped NumberField
namespace Density.Tower

variable (k : Type) [Field k] [NumberField k]

/-- In a quadratic field, a prime dividing the field discriminant
generates the square of a prime ideal. -/
theorem ramified_square (hk : finrank ℚ k = 2) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ (discr k).natAbs) : ∃ P : Ideal (𝓞 k), P^2 = primeIdealOf k p := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hdiv : (p:ℤ) ∣ discr k := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have h := mt (not_dvd_discr_iff_forall_liesOver k (𝓞 k) hpr).mpr (not_not.mpr hdiv)
  push Not at h
  obtain ⟨P,hP,hlo,hr⟩ := h
  let I := Ideal.span ({(p:ℤ)} : Set ℤ)
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hpr.ne_zero
  have hle : I.map (algebraMap ℤ (𝓞 k)) ≤ P :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq hlo.1)
  have he : I.map (algebraMap ℤ (𝓞 k)) = primeIdealOf k p := by
    rw [show I = Ideal.span {(p:ℤ)} from rfl,Ideal.map_span,Set.image_singleton,map_natCast]
    rfl
  have hsq : primeIdealOf k p ≤ P^2 := by
    rw [← he,← Ideal.ramificationIdx'_ne_one_iff hle,
      Ideal.ramificationIdx'_eq_ramificationIdx I P hI,Ne,Ideal.ramificationIdx_eq_one_iff]
    exact hr
  have hn : (primeIdealOf k p).absNorm = p^2 := by
    rw [primeIdealOf,Ideal.absNorm_span_natCast,RingOfIntegers.rank,hk]
  have hl : p^2 ≤ (P^2).absNorm := by
    rw [map_pow,← Ideal.natAbs_pow_inertiaDeg p P,Int.natAbs_natCast]
    exact Nat.pow_le_pow_left
      (Nat.le_self_pow (Ideal.inertiaDeg_pos P ℤ).ne' p) 2
  have hu : (P^2).absNorm ≤ p^2 := by
    rw [← hn]
    exact Nat.le_of_dvd (hn.symm ▸ pow_pos hp.pos _) (Ideal.absNorm_dvd_absNorm_of_le hsq)
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hsq
  rw [hJ,map_mul,le_antisymm hu hl] at hn
  have hj := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (hn.trans (mul_one _).symm)
  exact ⟨P,by rw [hJ,Ideal.absNorm_eq_one_iff.mp hj,← Ideal.one_eq_top,mul_one]⟩

theorem support_square (hk : finrank ℚ k = 2) (a : ℕ)
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ (discr k).natAbs) :
    ∃ J : Ideal (𝓞 k), J^2 = primeIdealOf k a := by
  induction a using Nat.recOnMul with
  | zero => exact ⟨0,by simp [primeIdealOf]⟩
  | one => exact ⟨1,by simp [primeIdealOf]⟩
  | prime p hp => exact ramified_square k hk hp (ha p hp dvd_rfl)
  | mul a b ia ib =>
    obtain ⟨I,hI⟩ := ia fun p hp h => ha p hp (dvd_mul_of_dvd_left h _)
    obtain ⟨J,hJ⟩ := ib fun p hp h => ha p hp (dvd_mul_of_dvd_right h _)
    exact ⟨I*J,by rw [mul_pow,hI,hJ,primeIdealOf,primeIdealOf,primeIdealOf,
      Nat.cast_mul,Ideal.span_singleton_mul_span_singleton]⟩

end Density.Tower
