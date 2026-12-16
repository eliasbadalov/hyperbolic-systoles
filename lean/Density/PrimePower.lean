import Density.SplitOrbit
import Density.Local

open NumberField Module Finset
open scoped Classical NumberField Pointwise
noncomputable section
namespace Density.SplitOrbit

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
  {p : ℕ} (o : SplitOrbit k E p)

def atPrime (g : E ≃ₐ[k] E) : Ideal (𝓞 E) := g⁻¹ • o.Q

lemma distinct {g h : E ≃ₐ[k] E} (hne : g ≠ h) :
    IsCoprime (o.atPrime g) (o.atPrime h) := by
  have hg : (o.atPrime g).IsMaximal := o.maximal g
  have hh : (o.atPrime h).IsMaximal := o.maximal h
  exact Ideal.isCoprime_of_isMaximal (o.separate.ne hne)

lemma translated (g : E ≃ₐ[k] E) (w : 𝓞 E) (j : ℕ) :
    w ∈ o.atPrime g ^ j ↔ act g w ∈ o.Q ^ j := by
  rw [atPrime, ← smul_pow', Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  rfl

lemma test (w : 𝓞 E) (j : ℕ) :
    (p:𝓞 E)^j ∣ w ↔ ∀ g : E ≃ₐ[k] E, act g w ∈ o.Q^j := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  change w ∈ primeIdealOf E p ^ j ↔ _
  rw [← o.factor, ← prod_pow]
  change w ∈ ∏ g, o.atPrime g ^ j ↔ _
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (fun g _ h _ hne => (o.distinct (g := g) (h := h) hne).pow)]
  simp only [Ideal.mem_iInf, mem_univ, forall_true_left, o.translated]

theorem residue_char (j : ℕ) : CharP (𝓞 E ⧸ o.Q^j) (p^j) := by
  constructor
  intro x
  rw [← map_natCast (Ideal.Quotient.mk (o.Q^j)), Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    have hd : (p:𝓞 E)^j ∣ (x:𝓞 E) := (o.test _ _).mpr fun g => by
      rwa [map_natCast]
    rw [← Nat.cast_pow] at hd
    have hn := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_singleton_le_span_singleton.mpr hd)
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
      Nat.pow_dvd_pow_iff (finrank_pos (R := ℚ) (M := E)).ne'] at hn
    exact hn
  · intro hd
    have h := Nat.cast_dvd_cast (α := 𝓞 E) hd
    rw [Nat.cast_pow] at h
    have ht := (o.test _ _).mp h 1
    rwa [map_natCast] at ht

def reduction : ReductionAt k E p where
  R := 𝓞 E ⧸ o.Q^2
  ring := inferInstance
  char := o.residue_char 2
  ρ := Ideal.Quotient.mk _
  faithful w h := (o.test w 2).mpr fun g => Ideal.Quotient.eq_zero_iff_mem.mp (h g)

lemma comp_zero (g : E ≃ₐ[k] E) (x : 𝓞 E) :
    component o.reduction g x = 0 ↔ x ∈ o.atPrime g ^ 2 := by
  rw [o.translated]
  exact Ideal.Quotient.eq_zero_iff_mem

end Density.SplitOrbit
