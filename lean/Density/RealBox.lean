import Density.CubeMap

open MeasureTheory UnitAddTorus Finset Filter Topology
open scoped Classical
noncomputable section
namespace Density.Box

variable {ι : Type} [Fintype ι]

theorem shrink (w : ι → ℝ) (hw : ∀ i, 0 < w i) {T : ℝ} (hb : T < ∏ i, w i) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, v i < w i) ∧ T < ∏ i, v i := by
  have hc : Continuous (fun t : ℝ => ∏ i, t * w i) := by fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, T < ∏ i, t * w i :=
    ((hc.continuousAt.continuousWithinAt (s := Set.Iio 1)).eventually
      (lt_mem_nhds (by simpa using hb : T < (fun t : ℝ => ∏ i, t * w i) 1)))
  obtain ⟨t,h,h₀,h₁⟩ := (ht.and (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num))).exists
  exact ⟨fun i => t*w i,fun i => mul_pos h₀ (hw i),fun i => mul_lt_of_lt_one_left (hw i) h₁,h⟩

theorem translated_box [Nonempty ι] (M : ι → ι → ℝ) (D : ℝ) (hD : 0 < D)
    (hsep : ∀ n : ι → ℤ, n ≠ 0 → 1 ≤ D * ∏ j, |∑ i, (n i:ℝ) * M i j|)
    (c w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hb : 2 * (4:ℝ)^Fintype.card ι * D < ∏ i, w i) :
    ∃ x : ι → ℝ, (∀ i, ∃ n : ℤ, (n:ℝ) = coords M x i) ∧
      ∀ i, |x i - c i| < w i := by
  obtain ⟨v,hv,hle,ht⟩ := shrink w hw hb
  let V := ∏ i, v i
  have hV : 0 < V := prod_pos fun i _ => hv i
  have hf (n : ι → ℤ) (hn : n ≠ 0) : V / D ≤ ∏ i, |freq M v n i| := by
    simp only [freq, abs_mul,abs_of_pos (hv _),prod_mul_distrib]
    rw [div_le_iff₀ hD]
    have h := mul_le_mul_of_nonneg_right (hsep n hn) hV.le
    rw [one_mul] at h
    exact h.trans_eq (by unfold V; ring)
  obtain ⟨t,he⟩ := torus_cover M v (V / D) ((lt_div_iff₀ hD).mpr ht) hf (torus M c)
  refine ⟨c - diff v t,fun i => ?_,fun i => ?_⟩
  · have hc : (coords M (c-diff v t) i : UnitAddCircle) = 0 := by
      have hi : (coords M (diff v t) i : UnitAddCircle) = (coords M c i : UnitAddCircle) :=
        congrFun he i
      rw [show coords M (c-diff v t) i = coords M c i - coords M (diff v t) i by
        simp [coords,mul_sub,sum_sub_distrib], AddCircle.coe_sub,hi,sub_self]
    simpa [zsmul_eq_mul] using ((AddCircle.coe_eq_zero_iff (1:ℝ)).mp hc)
  · rw [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact (in_box hv t i).trans_lt (hle i)

end Density.Box
