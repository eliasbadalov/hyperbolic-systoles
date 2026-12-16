import EveryGenus37.TraceOrder
import EveryGenus37.TraceQuatPower

/-! Restriction of signed levels to a marked auxiliary base subgroup. -/

namespace EveryGenus37.Trace

open Density.Quat NumberField
open scoped MatrixGroups UpperHalfPlane

theorem finite_level {K : Type} [Field K] [NumberField K] {ι : Type*}
    (Q : ι → Ideal (𝓞 K)) [∀ i, (Q i).IsMaximal] (d : ι → ℕ) (b : 𝓞 K) :
    ∀ i, Finite (localOnes (fun i => Q i ^ d i) b i) := by
  intro i
  have hn := Ideal.IsMaximal.ne_bot_of_isIntegral_int (Q i)
  have hf : Finite (𝓞 K ⧸ Q i ^ d i) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp (pow_ne_zero (d i) hn))
  let f := fun x : localOnes (fun i => Q i ^ d i) b i =>
    (x.val.re, x.val.imI, x.val.imJ, x.val.imK)
  apply Finite.of_injective f
  intro x y h
  simp only [f, Prod.mk.injEq] at h
  exact Subtype.ext (QuaternionAlgebra.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem card_level {R : Type} [CommRing R] {ι : Type*} [Fintype ι]
    (Q : ι → Ideal R) (d : ι → ℕ) (b : R) :
    (∏ i, Nat.card (localOnes (fun i => Q i ^ d i) b i)) =
      ∏ i, orderCard (Q i) b (d i) := by
  simp only [localOnes, orderCard, localCard, map_neg, map_one]

theorem trace_gap {K : Type} [Field K] [IsTotallyReal K] {σ₀ : K →+* ℂ}
    {b : 𝓞 K} {Γ : Subgroup SL(2, ℝ)} {L : ℝ}
    (s : Signature σ₀ (-1) b) (f : Γ →* Ones (-1) b)
    (hf : ∀ γ, s.action (f γ) = γ.val) (H : Subgroup (Ones (-1 : 𝓞 K) b))
    (ht : ∀ γ : H.map s.action, γ ≠ 1 → 2 * Real.exp (L / 2) < |Density.realTrace γ|) :
    ∀ x : Γ, f x ∈ H → x ≠ 1 → ∀ z : ℍ, L ≤ dist z (x • z) := by
  intro x hx hx' z
  let y : H.map s.action := ⟨x.val, f x, hx, hf x⟩
  have hy : y ≠ 1 := fun e => hx' (Subtype.ext
    (congrArg (fun a : H.map s.action => a.val) e))
  exact (Density.displacement_of_trace x.val z L (ht y hy)).le

end EveryGenus37.Trace
