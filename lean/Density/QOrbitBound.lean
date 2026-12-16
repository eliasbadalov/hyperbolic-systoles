import Density.UnitBound
import Density.QMass

open NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] {α b : 𝓞 E}

def cost (b : 𝓞 E) (A : Ideal (𝓞 E)) : ℝ :=
  reciprocalSum A ^ 4 * Fourier.factorSum b A

theorem cost_nonneg (b : 𝓞 E) (A : Ideal (𝓞 E)) : 0 ≤ cost b A :=
  mul_nonneg (by positivity) (Fourier.factorSum_nonneg b A)

theorem class_bound {t : Finset (Order b)} (ht : RepresentsNorm t α)
    (hs : Separated t) (ha : α ≠ 0) :
    (t.card:ℝ) ≤ (Ideal.span {α}).absNorm * (2:ℝ)^finrank ℚ E *
      cost b (Ideal.span {α}) := by
  let A := Ideal.span {α}
  have hn : A ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hd : 0 < (A.absNorm:ℝ) := by exact_mod_cast Ideals.pos hn
  let Z := Nat.card (Zeros (modNorm α (-1)) (modNorm α b))
  have hc : (t.card:ℝ) * Nat.card (Reduced b α)ˣ ≤ (Z:ℝ) * A.absNorm^2 := by
    exact_mod_cast (show t.card * Nat.card (Reduced b α)ˣ ≤ Z * A.absNorm^2 from
      orbit_count ht hs ha)
  have hz : (Z:ℝ) ≤ (A.absNorm:ℝ)^3 * 2^(finrank ℚ E) * Fourier.factorSum b A :=
    Fourier.zero_bound hn b
  have hu := unit_lower b ha
  apply (mul_le_mul_iff_left₀ (pow_pos hd 4)).mp
  calc
    _ ≤ (t.card:ℝ) * ((Nat.card (Reduced b α)ˣ:ℝ) * (reciprocalSum A)^4) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ (Z:ℝ) * (A.absNorm:ℝ)^2 * (reciprocalSum A)^4 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ ((A.absNorm:ℝ)^3 * 2^(finrank ℚ E) * Fourier.factorSum b A) *
        (A.absNorm:ℝ)^2 * (reciprocalSum A)^4 := by gcongr
    _ = _ := by unfold A cost; ring

variable [IsTotallyReal E] {R : ℝ}

theorem cancel_norm (σ : Places E) (a : normList E R) :
    ((Ideal.span {a.val}).absNorm:ℝ) * (128*R^2 / |evalInt σ a.val|) ≤
      32 * (4*R^2)^finrank ℚ E := by
  have hi : Function.Injective (evalInt σ) :=
    (realPlace σ).injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have ha : 0 < |evalInt σ a.val| :=
    abs_pos.mpr fun he => a.property.1 (hi (he.trans (map_zero _).symm))
  have h := prod_le_prod₀ (s := univ.erase σ)
    (fun τ _ => norm_nonneg (τ (a.val:E))) (fun τ _ => a.property.2 τ)
  rw [absNorm_embedding_product, ← prod_erase_mul _ _ (mem_univ σ), norm_eq_eval σ]
  rw [prod_const] at h
  have hc : finrank ℚ E = (univ.erase σ).card + 1 := by
    rw [card_erase_add_one (mem_univ σ),card_univ,Embeddings.card]
  rw [hc,pow_succ (4*R^2) (univ.erase σ).card]
  field_simp
  rw [mul_comm (4:ℝ) (R^2)] at h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg R)]

theorem family_bound [Fintype (normList E R)] (b : 𝓞 E) (σ : Places E) :
    ∃ F : Family b R, F.mass σ ≤ 32 * (4*R^2)^finrank ℚ E * 2^finrank ℚ E *
      ∑ a : normList E R, cost b (Ideal.span {a.val}) := by
  choose t ht hs using fun a : normList E R => irredundant b a.property.1
  refine ⟨⟨t,ht⟩,?_⟩
  rw [Family.mass,mul_sum]
  refine sum_le_sum fun a _ => ?_
  let A := Ideal.span {a.val}
  have h := class_bound (ht a) (hs a) a.property.1
  have hc := cost_nonneg b A
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [show ∀ x y z w : ℝ, x*y*z*w = x*w*y*z by intros; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cancel_norm σ a)
    (by positivity)) hc

end Density.Quat
