import EveryGenus37.TraceQuatIndex
import EveryGenus37.TraceSigned
import Density.QPlaces

/-! Trace control in the explicit quaternion order. The signed lift is
proved by the reduced norm even at nonsplit or degenerate finite levels. -/

namespace EveryGenus37.Trace

open Density.Quat NumberField
open scoped MatrixGroups UpperHalfPlane Classical

section Algebra

variable {R : Type} [CommRing R] {a b : R}

theorem norm_signed (x : Ones a b) (I : Ideal R) {η : R} (hη : η ^ 2 = 1)
    (hr : x.val.re - η ∈ I) (hi : x.val.imI ∈ I)
    (hj : x.val.imJ ∈ I) (hk : x.val.imK ∈ I) :
    2 * x.val.re - 2 * η ∈ I ^ 2 := by
  have hn := norm_one x
  rw [nrd_eq] at hn
  rw [show 2 * x.val.re - 2 * η =
    -η * ((x.val.re - η) ^ 2 - a*x.val.imI ^ 2 - b*x.val.imJ ^ 2 + a*b*x.val.imK ^ 2) by
      linear_combination η * hn + (η - 2*x.val.re) * hη]
  exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (Ideal.pow_mem_pow hr 2)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hi 2)))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hj 2)))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hk 2)))

theorem order_pos (x : Ones a b) (I : Ideal R)
    (h : reduceOnes (Ideal.Quotient.mk I) a b x = 1) :
    2 * x.val.re - 2 ∈ I ^ 2 := by
  have e : changeRing (Ideal.Quotient.mk I) a b x.val = 1 := congrArg Subtype.val h
  have hr : x.val.re - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact congrArg QuaternionAlgebra.re e
  simpa using norm_signed x I (by simp : (1 : R) ^ 2 = 1) hr
    (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg QuaternionAlgebra.imI e))
    (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg QuaternionAlgebra.imJ e))
    (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg QuaternionAlgebra.imK e))

theorem order_neg (x : Ones a b) (I : Ideal R)
    (h : reduceOnes (Ideal.Quotient.mk I) a b x = -1) :
    2 * x.val.re + 2 ∈ I ^ 2 := by
  have e : changeRing (Ideal.Quotient.mk I) a b x.val = -1 := congrArg Subtype.val h
  have hr : x.val.re - -1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_neg, map_one, sub_eq_zero]
    exact congrArg QuaternionAlgebra.re e
  have hc := fun (t : Q (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) → R ⧸ I)
    (ht : t (-1) = 0) => (congrArg t e).trans ht
  simpa using norm_signed x I (by simp : (-1 : R) ^ 2 = 1) hr
    (Ideal.Quotient.eq_zero_iff_mem.mp (hc QuaternionAlgebra.imI (by simp)))
    (Ideal.Quotient.eq_zero_iff_mem.mp (hc QuaternionAlgebra.imJ (by simp)))
    (Ideal.Quotient.eq_zero_iff_mem.mp (hc QuaternionAlgebra.imK (by simp)))

/-- The same sign function witnesses every slot, including every unpaired
slot and every positive detector coordinate. -/
theorem order_signs {ι J : Type*} (I : ι → Ideal R) (label : ι → Option J)
    {x : Ones (-1 : R) b} (hx : x ∈ orderLevel I b label) :
    ∃ s : J → ℤˣ, ∀ i,
      if ∃ j, label i = some j ∧ s j = -1
      then 2 * x.val.re + 2 ∈ I i ^ 2 else 2 * x.val.re - 2 ∈ I i ^ 2 := by
  classical
  obtain ⟨s, hs⟩ := hx
  refine ⟨s, fun i => ?_⟩
  have h := congrFun hs i
  rw [signs_apply] at h
  cases he : label i with
  | none =>
    rw [he] at h
    simpa using order_pos x (I i) h.symm
  | some j =>
    rw [he] at h
    rcases Int.units_eq_one_or (s j) with hj | hj
    · have hp : reduceOnes (Ideal.Quotient.mk (I i)) (-1) b x = 1 :=
        h.symm.trans (by simp [hj, signAt])
      simpa [hj] using order_pos x (I i) hp
    · have hn : reduceOnes (Ideal.Quotient.mk (I i)) (-1) b x = -1 :=
        h.symm.trans (by simp [hj, signAt])
      simpa [hj] using order_neg x (I i) hn

end Algebra

section RealPlaces

variable {K : Type} [Field K] [IsTotallyReal K] {σ : K →+* ℂ} {a b : 𝓞 K}

/-- Equality with either extreme at a definite place forces the corresponding
central quaternion, because the four summands in its shifted norm are positive. -/
theorem strict_order_compact (s : Signature σ a b) (x : Ones a b)
    (hx : x ≠ 1) (hx' : x ≠ -1) (τ : K →+* ℂ) (hτ : τ ≠ σ) :
    -2 < atReal τ ((2 * x.val.re : 𝓞 K) : K) ∧ atReal τ ((2 * x.val.re : 𝓞 K) : K) < 2 := by
  let f := evalInt τ
  let y := changeRing f a b x.val
  have hf : Function.Injective f := (realPlace τ).injective.comp RingOfIntegers.coe_injective
  have hm : y ≠ -1 := by
    intro hi
    apply hx'
    apply Subtype.ext
    apply change_injective hf
    change y = changeRing f a b (-1)
    rw [map_neg, map_one, hi]
  have hp : y ≠ 1 := by
    intro hi
    apply hx
    apply Subtype.ext
    apply change_injective hf
    change y = changeRing f a b 1
    rw [map_one, hi]
  obtain ⟨ha, hb⟩ := s.definite τ hτ
  have hpos (q : Q (f a) (f b)) (hq : q ≠ 0) : 0 < nrd q :=
    lt_of_le_of_ne ((sq_nonneg q.re).trans (definite_bounds ha hb q).1)
      (fun e => hq (definite_zero ha hb q e.symm))
  have hl := hpos (y + 1) (fun h => hm (eq_neg_of_add_eq_zero_left h))
  have hu := hpos (y - 1) (sub_ne_zero.mpr hp)
  have hy : nrd y = 1 := by unfold y; rw [nrd_change, Density.Quat.norm_one, map_one]
  change -2 < f (2*x.val.re) ∧ f (2*x.val.re) < 2
  rw [map_mul, map_ofNat]
  change -2 < 2*y.re ∧ 2*y.re < 2
  simp [nrd_eq] at hl hu hy
  constructor <;> nlinarith

end RealPlaces

section Group

variable {F K : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsTotallyReal K] [Algebra F K] [FiniteDimensional F K]
    {σ₀ : K →+* ℂ} {b : 𝓞 K} {J ι : Type*} [Fintype J] [Fintype ι]

/-- Direct matrix bound for an explicit norm-one subgroup. The matrix
trace identity and the strict compact-place bounds now follow from the
signature of (-1,b) and the exclusion of the central negative element. -/
theorem order_group_trace (s : Signature σ₀ (-1) b) (H : Subgroup (Ones (-1 : 𝓞 K) b))
    (hne : -1 ∉ H) {M : 𝓞 K} (hM : M ≠ 0)
    (hz : ∀ x ∈ H, M ^ 2 ∣ 2 * x.val.re - 2)
    (C : 𝓞 F) (P : J → Ideal (𝓞 F)) [∀ j, (P j).IsMaximal] (m : J → ℕ)
    (hc : Pairwise (fun i j => IsCoprime (P i ^ m i) (P j ^ m j)))
    (hC : Ideal.span {C ^ 2} = ∏ j, P j ^ m j)
    (σ : ∀ j, ι → 𝓞 K →+* (𝓞 F) ⧸ (P j ^ m j))
    (hs : ∀ j, SplitSlots (P j) (m j) (σ j))
    (ha : ∀ x ∈ H, ∀ j, SignedSlots (σ j) M (2 * x.val.re))
    (D : Ideal (𝓞 F)) [D.IsMaximal] (r : ℕ) (hr : r ≠ 0)
    (δ : ι → 𝓞 K →+* (𝓞 F) ⧸ (D ^ r))
    (hd : SplitSlots D r δ) (hu : ∀ i, IsUnit (δ i M))
    (hv : ∀ x ∈ H, ∀ i, δ i (2 * x.val.re) = 2)
    (hCD : C ∉ D) {p : ℕ} [CharP ((𝓞 F) ⧸ D) p] (hp : 6 < p)
    (hf : 40 ≤ Module.finrank ℚ F)
    {d : K} (hdC : d = algebraMap F K (C : F) * (M : K))
    (hden : ∀ ρ : K →+* ℂ, ρ ≠ σ₀ → 4 * (Module.finrank F K : ℝ) ≤ 3 * atReal ρ d ^ 2)
    (hd₀ : 2 ≤ atReal σ₀ d) {L : ℝ} (hL : L ≤ 4 * Real.log (atReal σ₀ d)) :
    ∀ γ : H.map s.action, γ ≠ 1 → 2 * Real.exp (L / 2) < |Density.realTrace γ| := by
  intro γ hγ
  obtain ⟨x, hx, he⟩ := γ.property
  have hx₁ : x ≠ 1 := fun e => hγ (Subtype.ext (he.symm.trans (by rw [e, map_one]; rfl)))
  have hx₂ : x ≠ -1 := fun e => hne (e ▸ hx)
  obtain ⟨t, ht, hdet⟩ := signed_relative hM (hz x hx) C P m hc hC σ hs (ha x hx)
    D r hr δ hd hu (hv x hx) hCD
  rw [← hdC] at ht
  have htr : Density.realTrace γ = atReal σ₀ ((2 * x.val.re : 𝓞 K) : K) := by
    rw [← he]
    apply Complex.ofReal_injective
    rw [atReal_coe]
    exact (s.trace x).symm
  rw [htr]
  exact trace_exponential (by linarith : 0 < atReal σ₀ d) hL
    (split_trace σ₀ ht (Ideal.Quotient.mk D) hdet hp hf
      (strict_order_compact s x hx₁ hx₂) hden (by nlinarith))

end Group

end EveryGenus37.Trace
