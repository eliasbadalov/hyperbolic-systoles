import EveryGenus37.SlitChart

/-!
The pointwise conformal inequality implies the local word budget. Strict
differentiability gives the chart Lipschitz estimate on a neighborhood.
Shrinking once more controls the density and the distortion of the
upper half-plane coordinate, also at a zero of the cone density.
-/

open Set Metric Filter
open scoped UpperHalfPlane unitInterval NNReal Topology
noncomputable section
namespace EveryGenus37.Slit

variable {Z : Type*} [TopologicalSpace Z] {D : Edges (@id Z)} {F : C(ℍ,Z)}
  {e : OpenPartialHomeomorph Z ℂ} {ρ : ℂ → ℝ} {z : ℍ}

theorem domination_to_slope (z : ℍ) (T : ℂ →L[ℝ] ℂ) {u ρ k : ℝ}
    (hu : 0 ≤ u) (hk : 0 ≤ k) (hd : k ≤ ρ)
    (h : ∀ v : ℂ, Real.exp u * ρ * ‖T v‖ = z.im⁻¹ * ‖v‖) :
    k * ‖T‖ * z.im ≤ 1 := by
  rcases hk.eq_or_lt with h0 | hpos
  · rw [← h0,zero_mul,zero_mul]
    exact zero_le_one
  have hρ : k ≤ Real.exp u * ρ :=
    hd.trans (le_mul_of_one_le_left (hk.trans hd) (Real.one_le_exp_iff.mpr hu))
  have hC : ‖T‖ ≤ z.im⁻¹ / k := by
    refine T.opNorm_le_bound (div_nonneg (inv_nonneg.mpr z.im_pos.le) hk) ?_
    intro v
    rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm,← h]
    exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
  calc
    _ ≤ k * (z.im⁻¹ / k) * z.im :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hk) z.im_pos.le
    _ = 1 := by rw [mul_div_cancel₀ _ hpos.ne',inv_mul_cancel₀ z.im_pos.ne']

def DensityChords (D : Edges (@id Z)) (e : OpenPartialHomeomorph Z ℂ) (ρ : ℂ → ℝ) : Prop :=
  ∀ {V : Set ℂ} {B : ℝ}, Convex ℝ V → V ⊆ e.target → 0 ≤ B →
    (∀ u ∈ V, ρ u ≤ B) → Chords D e V B

private theorem slack {a b c ε : ℝ} (h : a*b*c ≤ 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (a+δ)*(b+δ)*(c+δ) < 1+ε := by
  have ho : IsOpen {t : ℝ | (a+t)*(b+t)*(c+t) < 1+ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have hz : (a+0)*(b+0)*(c+0) < 1+ε := by simpa using (by linarith : a*b*c < 1+ε)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨r/2,half_pos hr,hs ?_⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
  exact half_lt_self hr

theorem coe_dist_near (z : ℍ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A ∈ 𝓝 z, ∀ x ∈ A, ∀ y ∈ A, dist (x:ℂ) y ≤ (z.im+δ) * dist x y := by
  let f (p : ℍ × ℍ) := p.2.im * Real.exp (dist p.1 p.2)
  have hf : Continuous f :=
    (UpperHalfPlane.continuous_im.comp continuous_snd).mul
      (continuous_fst.dist continuous_snd).rexp
  have ho : IsOpen {p | f p < z.im+δ} := isOpen_lt hf continuous_const
  have hz : f (z,z) < z.im + δ := by simpa [f] using hδ
  obtain ⟨A,hA,C,hC,h⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hz)
  refine ⟨A ∩ C, inter_mem hA hC, fun x hx y hy => ?_⟩
  have hm : y.im * Real.exp (dist x y) < z.im+δ := h (show (x,y) ∈ A ×ˢ C from ⟨hx.1,hy.2⟩)
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-dist x y))
    (Real.exp_pos (dist x y)).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at he
  have ht : Real.exp (dist x y) - 1 ≤ Real.exp (dist x y) * dist x y := by linarith
  exact (UpperHalfPlane.dist_coe_le x y).trans <|
    (mul_le_mul_of_nonneg_left ht y.im_pos.le).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm.le dist_nonneg

def developed (F : C(ℍ,Z)) (e : OpenPartialHomeomorph Z ℂ) (w : ℂ) : ℂ :=
  e (F (UpperHalfPlane.ofComplex w))

theorem local_chord_budget {T : ℂ →L[ℝ] ℂ} (hz : F z ∈ e.source) (hc : Convex ℝ e.target)
    (bound : DensityChords D e ρ) (hρ : ContinuousAt ρ (e (F z))) (hn : 0 ≤ ρ (e (F z)))
    (hT : HasStrictFDerivAt (developed F e) T (z:ℂ))
    (h : ρ (e (F z)) * ‖T‖ * z.im ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set ℍ, IsOpen U ∧ z ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, Budget D (reference F x y) ((1+ε)*dist x y) := by
  obtain ⟨δ,hδ,hs⟩ := slack h he
  let B := ρ (e (F z)) + δ
  have hB : 0 ≤ B := add_nonneg hn hδ.le
  have hV : e.target ∩ {w : ℂ | ρ w < B} ∈ 𝓝 (e (F z)) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hz))
      (hρ.preimage_mem_nhds (Iio_mem_nhds (show ρ (e (F z)) < B from lt_add_of_pos_right _ hδ)))
  obtain ⟨r,hr,hVr⟩ := Metric.mem_nhds_iff.mp hV
  have ch := bound (convex_ball (e (F z)) r) (fun _ h' => (hVr h').1) hB
    (fun _ h' => (show ρ _ < B from (hVr h').2).le)
  let K : ℝ≥0 := ⟨‖T‖+δ,add_nonneg (norm_nonneg _) hδ.le⟩
  obtain ⟨U,hU,hu⟩ := hT.exists_lipschitzOnWith_of_nnnorm_lt K
    (show ‖T‖ < ‖T‖+δ from lt_add_of_pos_right _ hδ)
  obtain ⟨A,hA,ha⟩ := coe_dist_near z hδ
  have heF : ContinuousAt (fun x => e (F x)) z :=
    (e.continuousAt hz).comp F.continuous.continuousAt
  have h0 := inter_mem (F.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz))
    (inter_mem (heF.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
      (inter_mem (UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds hU) hA))
  obtain ⟨s,hsp,hss⟩ := Metric.mem_nhds_iff.mp h0
  refine ⟨ball z s,isOpen_ball,mem_ball_self hsp, fun x hx y hy => ?_⟩
  have h1 := hss hx
  have h2 := hss hy
  have cost := (ch _ h1.2.1 _ h2.2.1).bound hc ((affine x y).map F.continuous)
    (fun t => (hss (segment_ball hx hy t)).1)
  have hl := hu.dist_le_mul _ h1.2.2.1 _ h2.2.2.1
  simp only [developed,UpperHalfPlane.ofComplex_apply] at hl
  refine cost.mono ((mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left (ha _ h1.2.2.2 _ h2.2.2.2) K.prop)) hB).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs.le dist_nonneg

end EveryGenus37.Slit

