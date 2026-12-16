import Density.Tower
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open NumberField Module
open scoped NumberField
namespace Density

/-- The residue field containing a root of a nonsquare has at least p²
elements. Count just the elements x + y·u. -/
theorem residue_size {p a : ℕ} (hp : p.Prime) (ha : ¬ IsSquare (a : ZMod p))
    {R : Type*} [Field R] [Finite R] [CharP R p] (u : R) (hu : u^2 = a) :
    p^2 ≤ Nat.card R := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (dvd_refl p) R
  have hi : Function.Injective φ := φ.injective
  have notin (x : ZMod p) : φ x ≠ u := by
    intro h
    apply ha
    refine ⟨x, hi ?_⟩
    rw [map_natCast, map_mul, h, ← pow_two, hu]
  let f (x : ZMod p × ZMod p) := φ x.1 + φ x.2 * u
  have hinj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    change φ x + φ y * u = φ z + φ w * u at he
    by_cases h : y = w
    · subst w
      exact Prod.ext (hi (add_right_cancel he)) rfl
    · exfalso
      apply notin ((z-x)/(y-w))
      rw [map_div₀, map_sub, map_sub, div_eq_iff (sub_ne_zero.mpr (hi.ne h))]
      linear_combination -he
  simpa only [Fintype.card_prod, Nat.card_eq_fintype_card, ZMod.card, pow_two] using
    Nat.card_le_card_of_injective f hinj

theorem inert_of_nonsquare {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {a p : ℕ} (root : 𝓞 K) (hr : root^2 = a)
    (hp : p.Prime) (ha : ¬ IsSquare (a : ZMod p)) :
    (primeIdealOf K p).IsPrime := by
  let I := primeIdealOf K p
  have hn : I.absNorm = p^2 := by
    unfold I primeIdealOf
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK]
  have hne : I ≠ ⊤ := by
    rw [ne_eq, ← Ideal.absNorm_eq_one_iff, hn]
    exact (one_lt_pow₀ hp.one_lt (by decide : (2:ℕ) ≠ 0)).ne'
  obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal I hne
  have hQ₀ : Q ≠ ⊥ := by
    intro h
    have hi := bot_unique (hIQ.trans_eq h)
    rw [hi, Ideal.absNorm_bot] at hn
    exact (pow_ne_zero 2 hp.ne_zero) hn.symm
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  let : Finite (𝓞 K ⧸ Q) := (Ideal.absNorm_ne_zero_iff Q).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hQ₀)
  let : CharP (𝓞 K ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact hIQ (Ideal.subset_span (Set.mem_singleton _))
  have hr' : (Ideal.Quotient.mk Q root)^2 = (a : 𝓞 K ⧸ Q) := by
    rw [← map_pow, hr, map_natCast]
  have hq : p^2 ≤ Q.absNorm := residue_size (R := 𝓞 K ⧸ Q) hp ha _ hr'
  obtain ⟨J, he⟩ := Ideal.dvd_iff_le.mpr hIQ
  rw [he, map_mul] at hn
  have hJ : J.absNorm = 1 := by
    have hpos : 0 < Q.absNorm := lt_of_lt_of_le (pow_pos hp.pos _) hq
    apply le_antisymm
    · apply Nat.le_of_mul_le_mul_left _ hpos
      rw [hn, mul_one]
      exact hq
    · by_contra! h
      rw [Nat.eq_zero_of_le_zero (by omega : J.absNorm ≤ 0), mul_zero] at hn
      exact (pow_ne_zero 2 hp.ne_zero) hn.symm
  have hi : I = Q := by rw [he, Ideal.absNorm_eq_one_iff.mp hJ, ← Ideal.one_eq_top, mul_one]
  change I.IsPrime
  rw [hi]
  exact hQ.isPrime

end Density
