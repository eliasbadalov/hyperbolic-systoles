import Transfer.Reserve

open Finset NumberField Module Density
open scoped NumberField MatrixGroups Classical
namespace Transfer

variable {E : Type} [Field E] [NumberField E] {σ : E →+* ℂ}

theorem element_trace (o : FullGroup σ) (x : o.units) (hx : x ≠ 1)
    (y : 𝓞 E) (hd : y^2 ∣ o.tr x - 2) {t : ℝ} (ht : 1 ≤ t)
    (hb : 4^finrank ℚ E * t < ((Ideal.span {y}).absNorm:ℝ)^2) :
    2*t < |realTrace (o.split x)| := by
  have hz : o.tr x - 2 ≠ 0 := by
    intro h
    have he := o.characteristic x
    rw [sub_eq_zero.mp h] at he
    change (x.val:o.Q)^2 - algebraMap E o.Q (algebraMap (𝓞 E) E 2) * (x.val:o.Q) + 1 = 0 at he
    rw [map_ofNat,map_ofNat] at he
    exact hx (Subtype.ext (Units.ext (norm_one_rigidity _ he)))
  have hl : ((Ideal.span {y}).absNorm:ℝ)^2 ≤ ((Ideal.span {o.tr x - 2}).absNorm:ℝ) := by
    have hne : (Ideal.span {o.tr x - 2}).absNorm ≠ 0 := by
      rwa [ne_eq,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot]
    have h := Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_span_singleton).mpr hd)
    rw [← Ideal.span_singleton_pow,map_pow] at h
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h
  by_contra! he
  apply (not_le.mpr hb)
  refine hl.trans ?_
  rw [absNorm_embedding_product]
  calc
    _ ≤ ∏ φ : E →+* ℂ, (4 * if φ = σ then t else 1) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro φ _
      change ‖φ (algebraMap (𝓞 E) E _)‖ ≤ _
      rw [map_sub,map_ofNat,map_sub,map_ofNat]
      apply (norm_sub_le _ _).trans
      by_cases hφ : φ = σ
      · subst φ
        rw [ite_eq_left rfl,o.splitTrace,Complex.norm_real,Real.norm_eq_abs]
        norm_num
        linarith
      · rw [ite_eq_right hφ]
        norm_num
        linarith [o.definite x φ hφ]
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Embeddings.card]; simp

theorem auxiliary_trace (o : FullGroup σ) (x : o.units) (hx : x ≠ 1)
    (y : ℕ) (hd : (y:𝓞 E)^2 ∣ o.tr x - 2) {t : ℝ} (ht : 1 ≤ t)
    (hb : 4^finrank ℚ E * t < ((y:ℝ)^finrank ℚ E)^2) :
    2*t < |realTrace (o.split x)| := by
  apply element_trace o x hx _ hd ht
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,Nat.cast_pow]
  exact hb

end Transfer
