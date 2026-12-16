import EveryGenus37.TraceLocal
import EveryGenus37.TraceReduction

/-! Clear the common factor M² before taking the relative trace. At each
undeleted prime of F, the paired terms cancel in the residue ring modulo
the doubled depth. At the detector, all terms vanish separately. -/

namespace EveryGenus37.Trace

open Finset

section Lift

variable {S : Type*} [CommRing S]

/-- A matrix over the doubled quotient suffices to prove the signed
trace congruence upstairs. -/
theorem trace_mem_of_reduction (I : Ideal S) {z η : S} (hη : η ^ 2 = 1)
    (A : Matrix (Fin 2) (Fin 2) (S ⧸ (I ^ 2))) (hA : A.det = 1)
    (ha : Ideal.Quotient.mk (I ^ 2) z = A.trace)
    (hl : ∀ i j, (A - Ideal.Quotient.mk (I ^ 2) η •
      (1 : Matrix (Fin 2) (Fin 2) (S ⧸ (I ^ 2)))) i j ∈
      I.map (Ideal.Quotient.mk (I ^ 2))) :
    z - 2 * η ∈ I ^ 2 := by
  let φ := Ideal.Quotient.mk (I ^ 2)
  have he : φ η ^ 2 = 1 := by rw [← map_pow, hη, map_one]
  have h := trace_mem_double_level (I.map φ) 1 hA he (by simpa using hl)
  rw [mul_one, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.mem_bot] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_ofNat, ha]
  exact h

/-- A simultaneous set of ideal tests, with repeated Euler factors elsewhere
irrelevant to this local divisibility argument. -/
theorem dvd_of_rows {J : Type*} [Fintype J] (I : J → Ideal S)
    (hc : Pairwise (fun i j => IsCoprime (I i) (I j)))
    {a y : S} (ha : Ideal.span {a} = ∏ j, I j)
    (hy : ∀ j, y ∈ I j) : a ∣ y := by
  rw [← Ideal.mem_span_singleton, ha, Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (fun i _ j _ hij => hc hij)]
  exact Ideal.mem_iInf.mpr (fun j => Ideal.mem_iInf.mpr (fun _ => hy j))

end Lift

section Slots

variable {R S A ι : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R S]
    [Fintype ι]

/-- Positive slots are fixed. Nontrivial cycles are negative pairs
matched across the two sides of a fourth-root orbit. -/
def SignedSlots (σ : ι → S →+* A) (M z : S) : Prop :=
  ∃ τ : ι → ι, Function.Involutive τ ∧ ∀ i,
    (τ i = i ∧ z - 2 ∈ Ideal.span {M ^ 2} * RingHom.ker (σ i)) ∨
    (τ i ≠ i ∧ IsUnit (σ i M) ∧ σ i z = -2 ∧ σ (τ i) z = -2 ∧
        σ (τ i) M ^ 2 = -(σ i M ^ 2))

theorem signed_sum [IsDomain S] (σ : ι → S →+* A) {M z x : S}
    (hM : M ≠ 0) (hx : z - 2 = M ^ 2 * x) (hs : SignedSlots σ M z) :
    ∑ i, σ i x = 0 := by
  obtain ⟨τ, hτ, hs⟩ := hs
  have hpos (i : ι) (h : z - 2 ∈ Ideal.span {M ^ 2} * RingHom.ker (σ i)) :
      σ i x = 0 := by
    obtain ⟨y, hy, e⟩ := Ideal.mem_span_singleton_mul.mp h
    have ey : x = y := mul_left_cancel₀ (pow_ne_zero 2 hM) (hx.symm.trans e.symm)
    rw [ey]
    exact hy
  have he (i : ι) : σ i z - 2 = σ i M ^ 2 * σ i x := by
    rw [← map_pow, ← map_mul, ← hx, map_sub, map_ofNat]
  apply sum_ninvolution τ _ _ (fun _ => mem_univ _) hτ
  · intro i
    rcases hs i with ⟨hi, h⟩ | ⟨_, hu, ha, hb, hv⟩
    · rw [hi, hpos i h, add_zero]
    · apply (hu.pow 2).mul_left_cancel
      have h := he (τ i)
      rw [hv, neg_mul] at h
      rw [mul_add, mul_zero, ← he i, neg_eq_iff_eq_neg.mp h.symm, ha, hb, add_neg_cancel]
  · intro i hi
    rcases hs i with ⟨_, h⟩ | h
    · exact (hi (hpos i h)).elim
    · exact h.1

/-- Explicit split-ring data. The cardinality is the integral module rank.
No equation about traces is part of this definition. -/
def SplitSlots (P : Ideal R) (m : ℕ) (σ : ι → S →+* R ⧸ (P ^ m)) : Prop :=
  (∀ i x, σ i (algebraMap R S x) = Ideal.Quotient.mk (P ^ m) x) ∧
    Function.Surjective (fun x : S => fun i => σ i x) ∧
    Fintype.card ι = Module.finrank R S

variable [IsDedekindDomain R] [IsDomain S] [IsIntegrallyClosed S]
    [Module.IsTorsionFree R S] [Module.Finite R S]

theorem signed_trace_mod (P : Ideal R) [P.IsMaximal] (m : ℕ)
    (σ : ι → S →+* R ⧸ (P ^ m)) (hs : SplitSlots P m σ)
    {M z x : S} (hM : M ≠ 0) (hx : z - 2 = M ^ 2 * x)
    (hc : SignedSlots σ M z) :
    Algebra.intTrace R S x ∈ P ^ m := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, intTrace_mod P m σ hs.1 hs.2.1 hs.2.2]
  exact signed_sum σ hM hx hc

theorem detector_trace_mod (P : Ideal R) [P.IsMaximal] (m : ℕ)
    (σ : ι → S →+* R ⧸ (P ^ m)) (hs : SplitSlots P m σ)
    {M z x : S} (hx : z - 2 = M ^ 2 * x)
    (hu : ∀ i, IsUnit (σ i M)) (hz : ∀ i, σ i z = 2) :
    Ideal.Quotient.mk (P ^ m) (Algebra.intTrace R S x) = 0 := by
  rw [intTrace_mod P m σ hs.1 hs.2.1 hs.2.2]
  apply sum_eq_zero
  intro i _
  apply ((hu i).pow 2).mul_left_cancel
  rw [← map_pow, ← map_mul, ← hx, map_sub, hz, map_ofNat, sub_self, mul_zero]

end Slots

section Global

variable {R S J ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsDedekindDomain R] [IsDomain S] [IsIntegrallyClosed S]
    [Module.IsTorsionFree R S] [Module.Finite R S] [Fintype J] [Fintype ι]

/-- Compute the integral numerator of the relative trace, divide it by
the base denominator C², and retain the detector congruence. The index
type J ranges over all primes above the retained marked rational primes. -/
theorem integral_numerator {M z : S} (hM : M ≠ 0) (hz : M ^ 2 ∣ z - 2)
    (C : R) (P : J → Ideal R) [∀ j, (P j).IsMaximal] (m : J → ℕ)
    (hc : Pairwise (fun i j => IsCoprime (P i ^ m i) (P j ^ m j)))
    (hC : Ideal.span {C ^ 2} = ∏ j, P j ^ m j)
    (σ : ∀ j, ι → S →+* R ⧸ (P j ^ m j))
    (hs : ∀ j, SplitSlots (P j) (m j) (σ j)) (ha : ∀ j, SignedSlots (σ j) M z)
    (D : Ideal R) [D.IsMaximal] (r : ℕ) (δ : ι → S →+* R ⧸ (D ^ r))
    (hd : SplitSlots D r δ) (hu : ∀ i, IsUnit (δ i M)) (hv : ∀ i, δ i z = 2)
    (hCD : C ∉ D) :
    ∃ x : S, ∃ t : R, z - 2 = M ^ 2 * x ∧ Algebra.intTrace R S x = C ^ 2 * t ∧
      Ideal.Quotient.mk (D ^ r) t = 0 := by
  obtain ⟨x, hx⟩ := hz
  have he := dvd_of_rows (fun j => P j ^ m j) hc hC (fun j =>
    signed_trace_mod (P j) (m j) (σ j) (hs j) hM hx (ha j))
  obtain ⟨t, ht⟩ := he
  refine ⟨x, t, hx, ht, ?_⟩
  have h := detector_trace_mod D r δ hd hx hu hv
  rw [ht, map_mul, map_pow] at h
  apply ((Ideal.Quotient.isUnit_mk_pow_of_notMem D (n := r) hCD).pow 2).mul_left_cancel
  rw [h, mul_zero]

end Global

end EveryGenus37.Trace
