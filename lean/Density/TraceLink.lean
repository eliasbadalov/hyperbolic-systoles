import Density.Global
import Density.Level
import Density.Geometry

open NumberField Module
open scoped NumberField MatrixGroups
namespace Density

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E]
    [Algebra k E] {a : ℕ}

/-- The norm-one trace data at a single signed element. The identity
modulo m yields x−2 = m²w. All remaining congruences are pointwise
paired deposits of w, with the multiplier D/p at the prime p. -/
structure TraceData (s : Primes.Lists a) (σ : E →+* ℂ) (m : 𝓞 E)
    (H : ℕ → Subgroup (E ≃ₐ[k] E)) (γ : SL(2,ℝ)) where
  x : 𝓞 E
  w : 𝓞 E
  identityDepth : (x:E)-2 = (m:E)^2 * (w:E)
  splitTrace : ‖σ x‖ = |realTrace γ|
  definite : ∀ φ : E →+* ℂ, φ ≠ σ → ‖φ x‖ ≤ 2
  paired : ∀ j < r, ∀ p ∈ s.primes j, ∃ c : ReductionAt k E p,
    Nonempty (Pairing c (H j) (H (j+1)) w (s.level / p))

theorem force_two (s : Primes.Lists a) (σ : E →+* ℂ) (m : 𝓞 E)
    (H : ℕ → Subgroup (E ≃ₐ[k] E))
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j)
    (hm : ∀ j < r, H j ≤ H (j+1))
    (hv : ValidLevel σ s.level m) (γ : SL(2,ℝ)) (u : TraceData s σ m H γ)
    (hγ : |realTrace γ| ≤ 2 * cutoff (finrank ℚ E)) :
    (u.x:E) = 2 := by
  let z : E := (u.w:E) / (s.level:E)^2
  have hd : (s.level:E) ≠ 0 := Nat.cast_ne_zero.mpr s.level_pos.ne'
  have hw : (u.w:E) = (s.level:E)^2 * z := (mul_div_cancel₀ _ (pow_ne_zero 2 hd)).symm
  have he : z * (fullLevel s.level m:E)^2 = (u.x:E)-2 := by
    have hN : (fullLevel s.level m:E) = (s.level:E)*m := by
      change algebraMap (𝓞 E) E _ = _
      rw [fullLevel, map_mul, map_natCast]
    rw [hN, u.identityDepth, hw]
    ring
  have hs := all_embeddings_small σ u.x z _ (finrank_pos (R := ℚ) (M := E)) he hv.split
    (fun φ hφ => ⟨hv.definite φ hφ, u.definite φ hφ⟩) (u.splitTrace.trans_le hγ)
  have hz := paired_zero s H hc hm u.w z hw u.paired hs
  rw [hz, zero_mul] at he
  exact sub_eq_zero.mp he.symm

/-- No condition on the identity element is needed. If the characteristic
equation holds in the division algebra, the trace test is strict. -/
theorem signed_trace {Q : Type} [DivisionRing Q] [Algebra E Q]
    (s : Primes.Lists a) (σ : E →+* ℂ) (m : 𝓞 E)
    (H : ℕ → Subgroup (E ≃ₐ[k] E))
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j)
    (hm : ∀ j < r, H j ≤ H (j+1))
    (hv : ValidLevel σ s.level m) (γ : SL(2,ℝ)) (u : TraceData s σ m H γ)
    (y : Q) (hy : y ≠ 1)
    (he : y^2 - algebraMap E Q (u.x:E) * y + 1 = 0) :
    2 * cutoff (finrank ℚ E) < |realTrace γ| := by
  by_contra! hγ
  rw [force_two s σ m H hc hm hv γ u hγ, map_ofNat] at he
  exact hy (norm_one_rigidity y he)

end Density
