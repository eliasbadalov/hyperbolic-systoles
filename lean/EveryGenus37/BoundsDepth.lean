import EveryGenus37.BoundsFactors
import Density.Level

namespace EveryGenus37.Bounds
open NumberField
open scoped NumberField

/-- A unit at the selected slot cannot coincide with an old level of M. -/
theorem unit_forces_zero {S A : Type*} [CommRing S] [CommRing A] [Nontrivial A]
    {M : S} {P : Ideal S} {v m : ℕ} {σ : S →+* A}
    (e : 0 < v ↔ M ∈ P) (ker : RingHom.ker σ = P ^ m) (unit : IsUnit (σ M)) :
    v = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hv
  have h : M ^ m ∈ RingHom.ker σ := by
    rw [ker]
    exact Ideal.pow_mem_pow (e.mp hv) m
  have hz := RingHom.mem_ker.mp h
  rw [map_pow] at hz
  exact (unit.pow m).ne_zero hz

/-- The rational field norm used for the box estimate gives exactly
the ideal norm charged in the index inequality. -/
theorem norm_span {E : Type} [Field E] [NumberField E] (d : ℕ) (z : 𝓞 E) :
    ((Ideal.span {(d : 𝓞 E) * z}).absNorm : ℝ) =
      |(Algebra.norm ℚ ((d : E) * (z : E)) : ℝ)| := by
  have e : (d : E) * (z : E) = (((d : 𝓞 E) * z : 𝓞 E) : E) := by simp
  rw [Ideal.absNorm_span_singleton, e, ← Algebra.coe_norm_int]
  simp

end EveryGenus37.Bounds
