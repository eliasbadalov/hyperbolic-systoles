import Density.Packing
import Density.CellBound
import Density.MeanBound

open Finset NumberField Module
open scoped NumberField Classical
noncomputable section
namespace Density.Average
open Quat Density.Lattice

variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

theorem abs_embed : |(embedMat E).det|^2 = ((discr E).natAbs:ℝ) := by
  rw [← abs_pow,det_embed,← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem embed_ne : (embedMat E).det ≠ 0 := by
  have h := abs_embed E
  intro he
  rw [he,abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  exact (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero E))) h.symm

theorem embedded (a : 𝓞 E) :
    (fun τ : Places E => evalInt τ a) ∈
      Submodule.span ℤ (Set.range (columnBasis (embedMat E) (embed_ne E))) := by
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨fun j => (Quat.integralBasis E).repr a j,?_⟩
  ext τ
  have h := congrArg (evalInt τ) ((Quat.integralBasis E).sum_repr a)
  simpa only [Finset.sum_apply,Pi.smul_apply,columns,Matrix.col_apply,embedMat,Matrix.of_apply,
    map_sum,map_zsmul] using h

theorem whole_box :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → C ≤ 4*R^2 →
      ∀ [Fintype (normList E R)], (Fintype.card (normList E R):ℝ) * |(embedMat E).det| ≤
        (4*(4*R^2))^finrank ℚ E := by
  obtain ⟨C,hC⟩ := box_points (embedMat E) (embed_ne E)
  refine ⟨C,?_⟩
  intro R hr hc _
  let f (a : normList E R) (τ : Places E) := evalInt τ a.val
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨τ⟩ := Fintype.card_pos_iff.mp
      (show 0 < Fintype.card (E →+* ℂ) by rw [Embeddings.card]; exact finrank_pos)
    have he : Function.Injective (evalInt τ) :=
      (realPlace τ).injective.comp (FaithfulSMul.algebraMap_injective _ _)
    exact Subtype.ext (he (congrFun h τ))
  rw [← Embeddings.card E ℂ]
  exact hC _ (by positivity) hc _ f hi (fun a => embedded E a.val)
    (fun a τ => (norm_eq_eval τ a.val).symm.trans_le (a.property.2 τ))

variable {E} {R : ℝ}

theorem det_ideal {I : Ideal (𝓞 E)} {a : 𝓞 E} (ha : a ≠ 0) (hi : a ∈ I) :
    (I.absNorm:ℝ) ≤ ∏ τ : Places E, |evalInt τ a| := by
  simp_rw [← norm_eq_eval]
  rw [← absNorm_embedding_product]
  exact Nat.cast_le.mpr (Ideals.le_norm (mt Ideal.span_singleton_eq_bot.mp ha)
    ((Ideal.span_singleton_le_iff_mem _).mpr hi))

theorem ideal_points [Fintype (normList E R)] (hr : 0 < R) (I : Ideal (𝓞 E)) (hi : I ≠ ⊥) :
    ((univ.filter fun a : normList E R => Ideal.span {a.val} ≤ I).card:ℝ) * I.absNorm ≤
      (4*(4*R^2))^finrank ℚ E := by
  let s := univ.filter fun a : normList E R => Ideal.span {a.val} ≤ I
  let f (a : normList E R) (τ : Places E) := evalInt τ a.val
  have hs (a : normList E R) (h : a ∈ s) := (Ideal.span_singleton_le_iff_mem I).mp
    (mem_filter.mp h).2
  have hn := finrank_pos (R := ℚ) (M := E)
  have : Nonempty (Places E) := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (E →+* ℂ) by rwa [Embeddings.card])
  have h := Box.count s f (fun _ => 4*R^2) (I.absNorm:ℝ) (by exact_mod_cast Ideals.pos hi)
    (fun _ => by positivity)
    (fun a _ τ => (norm_eq_eval τ a.val).symm.trans_le (a.property.2 τ))
    (fun a ha => det_ideal a.property.1 (hs a ha)) (by
      intro a ha b hb hab
      have he := det_ideal (sub_ne_zero.mpr (show a.val ≠ b.val from
        fun h => hab (Subtype.ext h))) (I.sub_mem (hs a ha) (hs b hb))
      simpa only [map_sub] using he)
  rw [prod_const,card_univ,Embeddings.card] at h
  refine h.trans ?_
  rw [show (4:ℝ)*(4*R^2) = 2*(2*(4*R^2)) by ring, mul_pow (2:ℝ) (2*(4*R^2))]
  exact mul_le_mul_of_nonneg_right (by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ finrank ℚ E from hn)) (by positivity)

end Density.Average
