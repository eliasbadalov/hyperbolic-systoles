import EveryGenus37.TraceGeometry
import EveryGenus37.TraceIntegral

/-! Combine the signed finite congruences and the archimedean estimates. -/

namespace EveryGenus37.Trace

open NumberField
open scoped MatrixGroups UpperHalfPlane

theorem clear_relative {F K : Type*} [Field F] [Field K] [Algebra F K]
    {z M x : K} {C t : F} (hM : M ≠ 0) (hC : C ≠ 0)
    (hx : z - 2 = M ^ 2 * x) (ht : Algebra.trace F K x = C ^ 2 * t) :
    t = Algebra.trace F K ((z - 2) / (algebraMap F K C * M) ^ 2) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hC)
  rw [← ht, ← smul_eq_mul, ← map_smul, Algebra.smul_def, map_pow, hx]
  congr 1
  have hc := (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr hC
  field_simp

section Relative

variable {F K J ι : Type*} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [FiniteDimensional F K] [Fintype J] [Fintype ι]

/-- The trace T is an integer of F, vanishing at D. The denominator C M
allows any deletion by changing C and the retained row set J. -/
theorem signed_relative {M z : 𝓞 K} (hM : M ≠ 0) (hz : M ^ 2 ∣ z - 2)
    (C : 𝓞 F) (P : J → Ideal (𝓞 F)) [∀ j, (P j).IsMaximal] (m : J → ℕ)
    (hc : Pairwise (fun i j => IsCoprime (P i ^ m i) (P j ^ m j)))
    (hC : Ideal.span {C ^ 2} = ∏ j, P j ^ m j)
    (σ : ∀ j, ι → 𝓞 K →+* (𝓞 F) ⧸ (P j ^ m j))
    (hs : ∀ j, SplitSlots (P j) (m j) (σ j)) (ha : ∀ j, SignedSlots (σ j) M z)
    (D : Ideal (𝓞 F)) [D.IsMaximal] (r : ℕ) (hr : r ≠ 0)
    (δ : ι → 𝓞 K →+* (𝓞 F) ⧸ (D ^ r))
    (hd : SplitSlots D r δ) (hu : ∀ i, IsUnit (δ i M)) (hv : ∀ i, δ i z = 2)
    (hCD : C ∉ D) :
    ∃ t : 𝓞 F, (t : F) =
        Algebra.trace F K (((z : K) - 2) / (algebraMap F K (C : F) * (M : K)) ^ 2) ∧
      Ideal.Quotient.mk D t = 0 := by
  obtain ⟨x, t, hx, ht, hdet⟩ := integral_numerator hM hz C P m hc hC σ hs ha D r δ hd hu hv hCD
  refine ⟨t, ?_, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_self hr (Ideal.Quotient.eq_zero_iff_mem.mp hdet))⟩
  have hCn : C ≠ 0 := fun e => hCD (e.symm ▸ D.zero_mem)
  have hxK := congrArg (algebraMap (𝓞 K) K) hx
  rw [map_sub, map_ofNat, map_mul, map_pow] at hxK
  have htF := congrArg (algebraMap (𝓞 F) F) ht
  rw [Algebra.algebraMap_intTrace (K := F) (L := K), map_mul, map_pow] at htF
  exact clear_relative (RingOfIntegers.coe_ne_zero_iff.mpr hM)
    (RingOfIntegers.coe_ne_zero_iff.mpr hCn) hxK htF

/-- Geometric consequence for one lift. The finite inputs are only split
reduction maps, signed local congruences and the common denominator ledger.
The trace used to control displacement is the matrix trace at the split place. -/
theorem signed_displacement [IsTotallyReal F] [IsTotallyReal K]
    {M z : 𝓞 K} (hM : M ≠ 0) (hz : M ^ 2 ∣ z - 2)
    (C : 𝓞 F) (P : J → Ideal (𝓞 F)) [∀ j, (P j).IsMaximal] (m : J → ℕ)
    (hc : Pairwise (fun i j => IsCoprime (P i ^ m i) (P j ^ m j)))
    (hC : Ideal.span {C ^ 2} = ∏ j, P j ^ m j)
    (σ : ∀ j, ι → 𝓞 K →+* (𝓞 F) ⧸ (P j ^ m j))
    (hs : ∀ j, SplitSlots (P j) (m j) (σ j)) (ha : ∀ j, SignedSlots (σ j) M z)
    (D : Ideal (𝓞 F)) [D.IsMaximal] (r : ℕ) (hr : r ≠ 0)
    (δ : ι → 𝓞 K →+* (𝓞 F) ⧸ (D ^ r))
    (hd : SplitSlots D r δ) (hu : ∀ i, IsUnit (δ i M)) (hv : ∀ i, δ i z = 2)
    (hCD : C ∉ D) {p : ℕ} [CharP ((𝓞 F) ⧸ D) p] (hp : 6 < p)
    (σ₀ : K →+* ℂ) (hf : 40 ≤ Module.finrank ℚ F)
    (hcomp : ∀ ρ : K →+* ℂ, ρ ≠ σ₀ → -2 < atReal ρ z ∧ atReal ρ z < 2)
    {d : K} (hdC : d = algebraMap F K (C : F) * (M : K))
    (hden : ∀ ρ : K →+* ℂ, ρ ≠ σ₀ → 4 * (Module.finrank F K : ℝ) ≤ 3 * atReal ρ d ^ 2)
    (hd₀ : 2 ≤ atReal σ₀ d) {L : ℝ} (hL : L ≤ 4 * Real.log (atReal σ₀ d))
    (γ : SL(2, ℝ)) (hγ : Density.realTrace γ = atReal σ₀ z) (x : ℍ) :
    L < dist x (γ • x) := by
  obtain ⟨t, ht, hdet⟩ := signed_relative hM hz C P m hc hC σ hs ha D r hr δ hd hu hv hCD
  rw [← hdC] at ht
  exact split_displacement σ₀ ht (Ideal.Quotient.mk D) hdet hp hf hcomp hden hd₀ hL γ hγ x

end Relative

end EveryGenus37.Trace
