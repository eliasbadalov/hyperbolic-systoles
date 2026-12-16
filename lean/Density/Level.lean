import Density.Widths
import Density.Products
import Mathlib.NumberTheory.NumberField.Norm

open Real NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density

variable {E : Type} [Field E] [NumberField E]

def fullLevel (D : ℕ) (m : 𝓞 E) : 𝓞 E := D*m
def levelIdeal (D : ℕ) (m : 𝓞 E) : Ideal (𝓞 E) := Ideal.span {fullLevel D m}

theorem absNorm_embedding_product (x : 𝓞 E) :
    ((Ideal.span {x}).absNorm:ℝ) = ∏ σ : E →+* ℂ, ‖σ x‖ := by
  rw [Ideal.absNorm_span_singleton]
  have h := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (x:E))
  rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ)
    (fun f => ‖f x‖) (fun φ => ‖φ x‖) (by intro; rfl), ← Algebra.coe_norm_int] at h
  rw [← h]
  simp [Complex.norm_intCast]

structure ValidLevel (σ : E →+* ℂ) (D : ℕ) (m : 𝓞 E) : Prop where
  nonzero : fullLevel D m ≠ 0
  split : cutoff (finrank ℚ E) * ((2:ℝ)^B)^2 ≤ ‖σ (fullLevel D m)‖^2
  definite : ∀ φ : E →+* ℂ, φ ≠ σ → (2:ℝ)^B ≤ ‖φ (fullLevel D m)‖
  norm : (A:ℝ)*scale (finrank ℚ E) ≤ log (levelIdeal D m).absNorm ∧
    log (levelIdeal D m).absNorm ≤ ((A:ℝ)+1)*scale (finrank ℚ E)

theorem place_level [IsTotallyReal E] (box : IdealBoxInput)
    (σ : E →+* ℂ) (hδ : (discr E).natAbs ≤ 2^(C*finrank ℚ E))
    {a : ℕ} (s : Primes.Lists a) (m₀ : 𝓞 E) :
    ∃ m : 𝓞 E, 2 * (s.level : 𝓞 E)^2 ∣ m - m₀ ∧ ValidLevel σ s.level m := by
  have hn := finrank_pos (R := ℚ) (M := E)
  have hc := Embeddings.card E ℂ
  have hδ' : (0:ℝ) < (discr E).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero E)
  have hD : (0:ℝ) < s.level := by exact_mod_cast s.level_pos
  have hvol := box_budget hn σ hc hδ' hD (by exact_mod_cast hδ)
    (by exact_mod_cast s.level_bound)
  obtain ⟨m, hm, hx⟩ := choose_level box s.level s.level_pos.ne' m₀ _
    (size_pos σ (finrank ℚ E)) hvol
  let N := fullLevel s.level m
  have hu (φ : E →+* ℂ) :
      sizeAt σ (finrank ℚ E) φ < ‖φ N‖ ∧ ‖φ N‖ < 2*sizeAt σ (finrank ℚ E) φ := by
    have ht : ((φ N).re:ℂ) = φ N :=
      (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply N
    have hp : 0 < (φ N).re := (size_pos σ _ φ).trans (hx φ).1
    have he : ‖φ N‖ = (φ N).re := by
      calc
        _ = ‖((φ N).re:ℂ)‖ := congrArg norm ht.symm
        _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    rw [he]
    exact hx φ
  refine ⟨m, hm, ?_, ?_, ?_, ?_⟩
  · have h := (size_pos σ _ σ).trans (hu σ).1
    intro hzero
    change N = 0 at hzero
    rw [hzero, show ((0:𝓞 E):E) = 0 by rfl, map_zero, norm_zero] at h
    exact lt_irrefl _ h
  · rw [← size_first σ]
    exact pow_le_pow_left₀ (size_pos σ _ σ).le (hu σ).1.le _
  · intro φ hφ
    rw [← size_other σ (finrank ℚ E) φ hφ]
    exact (hu φ).1.le
  · unfold levelIdeal
    rw [absNorm_embedding_product]
    exact log_norm_bounds σ hc (fun φ => ‖φ N‖) hu

end Density
