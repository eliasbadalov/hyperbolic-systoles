import EveryGenus37.TraceIntegral

/-! Obtain the row hypotheses from split residue isomorphisms, local
determinant-one reductions, and paired fourth-root orbits. -/

namespace EveryGenus37.Trace

variable {S A ι : Type*} [CommRing S] [CommRing A]

/-- Local matrix data in the doubled quotient. -/
def AtSign (I : Ideal S) (z η : S) : Prop :=
  ∃ B : Matrix (Fin 2) (Fin 2) (S ⧸ (I ^ 2)),
    B.det = 1 ∧ Ideal.Quotient.mk (I ^ 2) z = B.trace ∧
    ∀ i j, (B - Ideal.Quotient.mk (I ^ 2) η •
      (1 : Matrix (Fin 2) (Fin 2) (S ⧸ (I ^ 2)))) i j ∈ I.map (Ideal.Quotient.mk (I ^ 2))

theorem AtSign.trace_mem {I : Ideal S} {z η : S} (h : AtSign I z η) (he : η ^ 2 = 1) :
    z - 2 * η ∈ I ^ 2 := by
  obtain ⟨A, hA, htr, hl⟩ := h
  exact trace_mem_of_reduction I he A hA htr hl

theorem AtSign.image {I : Ideal S} {z η : S} (h : AtSign I z η) (he : η ^ 2 = 1)
    (σ : S →+* A) (hk : I ^ 2 ≤ RingHom.ker σ) : σ z = 2 * σ η := by
  have e := RingHom.mem_ker.mp (hk (h.trace_mem he))
  rwa [map_sub, map_mul, map_ofNat, sub_eq_zero] at e

theorem AtSign.positive {I : Ideal S} {z : S} (h : AtSign I z 1) :
    z - 2 ∈ I ^ 2 := by simpa using h.trace_mem (by simp)

/-- All prime-power levels already in M are positive, even above a deleted row. -/
theorem positive_levels [Fintype ι] {M z : S} (B : ι → Ideal S)
    (hc : Pairwise (fun i j => IsCoprime (B i) (B j)))
    (hB : Ideal.span {M} = ∏ i, B i) (hl : ∀ i, AtSign (B i) z 1) :
    M ^ 2 ∣ z - 2 := by
  apply dvd_of_rows (fun i => B i ^ 2) (fun _ _ hij => (hc hij).pow)
  · rw [← Ideal.span_singleton_pow, hB, Finset.prod_pow]
  · exact fun i => (hl i).positive

/-- A positive slot may coexist with nontrivial M-depth at the very same prime.
Keep that depth in U and put the other prime factors of M in B. -/
theorem positive_slot {M z : S} (hM : M ^ 2 ∣ z - 2)
    {J U B : Ideal S} (he : Ideal.span {M} = B * U) (hc : IsCoprime B (U * J))
    (hl : AtSign (U * J) z 1) :
    z - 2 ∈ Ideal.span {M ^ 2} * J ^ 2 := by
  have hB : z - 2 ∈ B ^ 2 := by
    have e := Ideal.mem_span_singleton.mpr hM
    rw [← Ideal.span_singleton_pow, he, mul_pow] at e
    exact Ideal.mul_le_left e
  rw [← Ideal.span_singleton_pow, he, mul_pow, mul_assoc, ← mul_pow,
    Ideal.mul_eq_inf_of_isCoprime hc.pow]
  exact ⟨hB, hl.positive⟩

/-- Deduce all signed residue relations from the local matrices. -/
theorem slots_of_levels (σ : ι → S →+* A) (J : ι → Ideal S)
    (hk : ∀ i, RingHom.ker (σ i) = J i ^ 2) {M z : S} (hM : M ^ 2 ∣ z - 2)
    (τ : ι → ι) (hτ : Function.Involutive τ)
    (hp : ∀ i, τ i = i → ∃ U B : Ideal S, Ideal.span {M} = B * U ∧
      IsCoprime B (U * J i) ∧ AtSign (U * J i) z 1)
    (hn : ∀ i, τ i ≠ i → AtSign (J i) z (-1) ∧ IsUnit (σ i M) ∧
      ∃ u : A, u ^ 2 = -1 ∧ (σ (τ i) M = u * σ i M ∨ σ (τ i) M = -(u * σ i M))) :
    SignedSlots σ M z := by
  have hneg (i : ι) (hi : τ i ≠ i) : σ i z = -2 := by
    simpa using (hn i hi).1.image (by simp) (σ i) (hk i).ge
  refine ⟨τ, hτ, fun i => ?_⟩
  by_cases he : τ i = i
  · obtain ⟨U, B, h, hc, hl⟩ := hp i he
    left
    exact ⟨he, by rw [hk]; exact positive_slot hM h hc hl⟩
  · obtain ⟨_, hu, u, heq, hs⟩ := hn i he
    have ht : τ (τ i) ≠ τ i := by rw [hτ i]; exact Ne.symm he
    right
    refine ⟨he, hu, hneg i he, hneg (τ i) ht, ?_⟩
    rcases hs with e | e <;> rw [e] <;> simp [mul_pow, heq]

section Split

variable {R : Type*} [CommRing R] [Algebra R S] [Fintype ι]

/-- Slot surjectivity is exactly Chinese remaindering across pairwise
coprime powers, followed by the split residue isomorphisms. -/
theorem split_of_crt (P : Ideal R) (m : ℕ) (J : ι → Ideal S)
    (hc : Pairwise (fun i j => IsCoprime (J i) (J j)))
    (e : ∀ i, (S ⧸ J i) ≃+* (R ⧸ (P ^ m)))
    (he : ∀ i x, e i (Ideal.Quotient.mk (J i) (algebraMap R S x)) =
      Ideal.Quotient.mk (P ^ m) x)
    (hcard : Fintype.card ι = Module.finrank R S) :
    SplitSlots P m (fun i => (e i).toRingHom.comp (Ideal.Quotient.mk (J i))) := by
  refine ⟨he, ?_, hcard⟩
  intro y
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := J) hc (fun i => (e i).symm (y i))
  refine ⟨r, funext (fun i => ?_)⟩
  exact (congrArg (e i) (hr i)).trans ((e i).apply_symm_apply (y i))

theorem split_ker (I : Ideal S) (e : (S ⧸ I) ≃+* A) :
    RingHom.ker (e.toRingHom.comp (Ideal.Quotient.mk I)) = I := by
  ext x
  change e (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

end Split

end EveryGenus37.Trace
