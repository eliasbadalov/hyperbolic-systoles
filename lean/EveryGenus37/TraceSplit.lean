import EveryGenus37.Trace
import Mathlib.RingTheory.Trace.Basic

/-! Real fibres of a relative trace, including the fibre with one split slot. -/

namespace EveryGenus37.Trace

open Finset NumberField NumberField.InfinitePlace

section RealBounds

variable {ι : Type*}

private theorem compact_term {z d r : ℝ} (hr : 0 < r)
    (hz : -2 < z ∧ z < 2) (hd : 4 * r ≤ 3 * d ^ 2) :
    -3 / r < (z - 2) / d ^ 2 ∧ (z - 2) / d ^ 2 < 0 := by
  have hp : 0 < d ^ 2 := by linarith
  constructor
  · rw [div_lt_div_iff₀ hr hp]
    nlinarith [mul_lt_mul_of_pos_right hz.1 hr]
  · exact div_neg_of_neg_of_pos (by linarith [hz.2]) hp

theorem compact_fibre {s : Finset ι} (hs : s.Nonempty) {z d : ι → ℝ}
    {r : ℝ} (hr : 0 < r) (hcard : (s.card : ℝ) ≤ r)
    (hz : ∀ i ∈ s, -2 < z i ∧ z i < 2)
    (hd : ∀ i ∈ s, 4 * r ≤ 3 * d i ^ 2) :
    -3 < ∑ i ∈ s, (z i - 2) / d i ^ 2 ∧ (∑ i ∈ s, (z i - 2) / d i ^ 2) < 0 := by
  have h i hi := compact_term hr (hz i hi) (hd i hi)
  constructor
  · have hsum := sum_lt_sum_of_nonempty hs (fun i hi => (h i hi).1)
    rw [sum_const, nsmul_eq_mul] at hsum
    refine lt_of_le_of_lt ?_ hsum
    rw [← mul_div_assoc, le_div_iff₀ hr]
    linarith
  · have hsum := sum_lt_sum_of_nonempty hs (fun i hi => (h i hi).2)
    rw [sum_const_zero] at hsum
    exact hsum

theorem compact_remainder {s : Finset ι} {z d : ι → ℝ}
    {r : ℝ} (hr : 0 < r) (hcard : (s.card : ℝ) ≤ r)
    (hz : ∀ i ∈ s, -2 < z i ∧ z i < 2)
    (hd : ∀ i ∈ s, 4 * r ≤ 3 * d i ^ 2) :
    |∑ i ∈ s, (z i - 2) / d i ^ 2| ≤ 3 := by
  rcases s.eq_empty_or_nonempty with e | hs
  · simp [e]
  · obtain ⟨hl, hu⟩ := compact_fibre hs hr hcard hz hd
    exact abs_le.mpr ⟨hl.le, by linarith⟩

theorem split_term {z d x : ℝ} (hd : 2 ≤ d ^ 2)
    (h : 6 < |(z - 2) / d ^ 2 + x|) (hx : |x| ≤ 3) :
    2 * d ^ 2 < |z| := by
  have hp : 0 < d ^ 2 := by linarith
  have hmain : 3 < |(z - 2) / d ^ 2| := by
    linarith [abs_add_le ((z - 2) / d ^ 2) x]
  rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp] at hmain
  have hu := abs_sub z 2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hu
  linarith

end RealBounds

section Fields

variable {F K : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [IsTotallyReal K] [Algebra F K] [FiniteDimensional F K]

/-- The signed real homomorphism underlying a complex embedding of a totally real field. -/
noncomputable def atReal (σ : K →+* ℂ) : K →+* ℝ :=
  (IsTotallyReal.complexEmbedding_isReal σ).embedding

theorem atReal_coe (σ : K →+* ℂ) (x : K) : (atReal σ x : ℂ) = σ x :=
  ComplexEmbedding.IsReal.coe_embedding_apply (IsTotallyReal.complexEmbedding_isReal σ) x

/-- Evaluate the actual field trace in a real fibre. The complex algebra structure
here is the one defined by the selected place of the base. -/
theorem fibre_formula [Algebra F ℂ] (w : InfinitePlace F)
    (hw : algebraMap F ℂ = embedding w) {t : 𝓞 F} {z d : K}
    (ht : (t : F) = Algebra.trace F K ((z - 2) / d ^ 2)) :
    realVal w t = ∑ σ : K →ₐ[F] ℂ,
      (atReal σ.toRingHom z - 2) / atReal σ.toRingHom d ^ 2 := by
  apply Complex.ofReal_injective
  change ((embedding_of_isReal (IsTotallyReal.isReal w) (t : F)) : ℂ) = _
  rw [embedding_of_isReal_apply, ← hw, ht, trace_eq_sum_embeddings ℂ, Complex.ofReal_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  simp only [map_div₀, map_sub, map_ofNat, map_pow, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_ofNat, Complex.ofReal_pow, atReal_coe, AlgHom.toRingHom_eq_coe]
  rfl

variable (σ₀ : K →+* ℂ)

/-- A compact place of F sees only compact lifts to K. -/
theorem compact_at_place (w : InfinitePlace F)
    (hw : w ≠ InfinitePlace.mk (σ₀.comp (algebraMap F K))) {t : 𝓞 F} {z d : K}
    (ht : (t : F) = Algebra.trace F K ((z - 2) / d ^ 2))
    (hz : ∀ σ : K →+* ℂ, σ ≠ σ₀ → -2 < atReal σ z ∧ atReal σ z < 2)
    (hd : ∀ σ : K →+* ℂ, σ ≠ σ₀ → 4 * (Module.finrank F K : ℝ) ≤ 3 * atReal σ d ^ 2) :
    -3 < realVal w t ∧ realVal w t < 0 := by
  let : Algebra F ℂ := (embedding w).toAlgebra
  have ne (σ : K →ₐ[F] ℂ) : σ.toRingHom ≠ σ₀ := by
    intro h
    have he : σ.toRingHom.comp (algebraMap F K) = embedding w :=
      RingHom.ext (fun x => σ.commutes x)
    rw [h] at he
    exact hw (by rw [he, mk_embedding])
  have hr : 0 < Module.finrank F K := Module.finrank_pos
  have hn : (univ : Finset (K →ₐ[F] ℂ)).Nonempty := by
    rw [← card_pos, card_univ, AlgHom.card]
    exact hr
  rw [fibre_formula w rfl ht]
  apply compact_fibre hn (r := Module.finrank F K) (by exact_mod_cast hr)
  · rw [card_univ, AlgHom.card]
  · exact fun σ _ => hz _ (ne σ)
  · exact fun σ _ => hd _ (ne σ)

/-- One exceptional embedding in the entire top field. The hypotheses specify
the relative trace, its detector, bounds on the other embeddings, and the
minimum denominator in the exceptional embedding. -/
theorem split_trace {t : 𝓞 F} {z d : K}
    (ht : (t : F) = Algebra.trace F K ((z - 2) / d ^ 2))
    {S : Type*} [CommRing S] (φ : 𝓞 F →+* S) (hφ : φ t = 0)
    {p : ℕ} [CharP S p] (hp : 6 < p)
    (hf : 40 ≤ Module.finrank ℚ F)
    (hz : ∀ σ : K →+* ℂ, σ ≠ σ₀ → -2 < atReal σ z ∧ atReal σ z < 2)
    (hd : ∀ σ : K →+* ℂ, σ ≠ σ₀ → 4 * (Module.finrank F K : ℝ) ≤ 3 * atReal σ d ^ 2)
    (hd₀ : 2 ≤ atReal σ₀ d ^ 2) :
    2 * atReal σ₀ d ^ 2 < |atReal σ₀ z| := by
  classical
  let w₀ := InfinitePlace.mk (σ₀.comp (algebraMap F K))
  have hc (w : InfinitePlace F) (hw : w ≠ w₀) := compact_at_place σ₀ w hw ht hz hd
  have htn : t ≠ 0 := by
    have he : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
      simpa [IsTotallyReal.mult_eq] using (sum_mult_eq (K := F))
    have hn : (univ.erase w₀).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ w₀), card_univ, he]
      omega
    obtain ⟨w, hw⟩ := hn
    have hu := (hc w (mem_erase.mp hw).1).2
    intro heq
    rw [heq, map_zero] at hu
    exact lt_irrefl _ hu
  have he := escape_six w₀ (detector_of_char φ htn hφ hp)
    (fun w hw => ⟨(hc w hw).1.le, (hc w hw).2.le⟩) hf
  let : Algebra F ℂ := (embedding w₀).toAlgebra
  let ρ : K →ₐ[F] ℂ := { σ₀ with
    commutes' := fun x => by
      change σ₀.comp (algebraMap F K) x = embedding w₀ x
      rw [show embedding w₀ = σ₀.comp (algebraMap F K) from
        embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)] }
  rw [fibre_formula w₀ rfl ht, ← add_sum_erase _ _ (mem_univ ρ)] at he
  refine split_term hd₀ he ?_
  have ne (σ : K →ₐ[F] ℂ) (hσ : σ ∈ univ.erase ρ) : σ.toRingHom ≠ σ₀ := by
    intro e
    apply (mem_erase.mp hσ).1
    exact AlgHom.ext (fun x => DFunLike.congr_fun e x)
  have hr : 0 < Module.finrank F K := Module.finrank_pos
  apply compact_remainder (r := Module.finrank F K) (by exact_mod_cast hr)
  · rw [card_erase_of_mem (mem_univ ρ), card_univ, AlgHom.card]
    exact_mod_cast Nat.sub_le _ _
  · exact fun σ hσ => hz _ (ne σ hσ)
  · exact fun σ hσ => hd _ (ne σ hσ)

end Fields

end EveryGenus37.Trace
