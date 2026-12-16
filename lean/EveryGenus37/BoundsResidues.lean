import EveryGenus37.BoundsPeriod
import EveryGenus37.BoundsBump

/-! A single finite nonnegative weighting of the integers in the box.
For each ideal satisfying the spacing inequality, every residue class
has the same positive main term up to the relative Fourier error. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box MeasureTheory UnitAddTorus NumberField Module Finset
open scoped NumberField nonZeroDivisors Classical
attribute [local instance] Measure.Subtype.measureSpace segment_probability

variable {E : Type} [Field E] [NumberField E]

theorem class_integral {c w : Place E → ℝ} {δ : ℝ} (hw : ∀ i, 0 < w i)
    (I : Ideal (𝓞 E)) (a : 𝓞 E)
    (T : Finset (𝓞 E)) (hT : ∀ z, inBox c w δ z → z ∈ T) :
    (∫ t, classBump I c w δ a t) =
      ∑ z ∈ T, if z - a ∈ I then localWeight c w δ z else 0 := by
  simp_rw [class_sum hw I a _ T hT]
  rw [integral_finsetSum]
  · refine sum_congr rfl ?_
    intro z _
    by_cases h : z - a ∈ I <;> simp [h, localWeight]
  intro z _
  by_cases h : z - a ∈ I
  · simpa only [h, ite_true] using (bump_cont c w δ z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simp [h]

variable [IsTotallyReal E]

theorem residue_weights (c w : Place E → ℝ) (hw : ∀ i, 0 < w i) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : Finset (𝓞 E), (∀ z ∈ T, inBox c w δ z ∧ 0 ≤ localWeight c w δ z) ∧
    ∀ I : Ideal (𝓞 E), I ≠ ⊥ →
      (12 : ℝ) ^ finrank ℚ E ≤ (∏ i, w i) / ((discr E).natAbs * (I.absNorm : ℝ)) →
      ∃ B : ℝ, 0 < B ∧ ∀ a : 𝓞 E,
        |(∑ z ∈ T, if z - a ∈ I then localWeight c w δ z else 0) - B| ≤
          (1/24 : ℝ) ^ finrank ℚ E * B := by
  let T := (box_finite c w δ).toFinset
  have hT (z) : inBox c w δ z → z ∈ T := by simp [T]
  refine ⟨T, fun z hz => ⟨by simpa [T] using hz,
    integral_nonneg (fun _ => le_max_left _ _)⟩, ?_⟩
  intro I hi space
  obtain ⟨b,hb⟩ := ideal_basis I hi
  let M : Place E → Place E → ℝ := dualMatrix b
  have off := ideal_offzero hi b hb w hw space
  have hk : (1 / 24 : ℝ) ^ finrank ℚ E < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) finrank_pos.ne'
  let y (a : 𝓞 E) := torus M (emb a)
  have hy : y 0 = 0 := by funext i; simp [y, emb, torus, coords]
  have hc : Continuous (classBump I c w δ 0) := by
    rw [show classBump I c w δ 0 = _ from funext fun t => class_sum hw I 0 t T hT]
    apply continuous_finsetSum
    intro z _
    by_cases h : z - 0 ∈ I
    · simpa only [h, ite_true] using bump_cont c w δ z
    · simp only [h, ite_false]
      exact continuous_const
  have hn (t) : 0 ≤ classBump I c w δ 0 t := by
    rw [class_sum hw I 0 _ T hT]
    exact sum_nonneg fun z _ => ite_nonneg (le_max_left _ _) le_rfl
  have hp : ∃ t, 0 < classBump I c w δ 0 t := by
    obtain ⟨t,ht⟩ := (push_quotient off hk).surjective (torus M (-c))
    have hzero : torus M (quad w t - -c) = 0 := by rw [torus_sub]; exact sub_eq_zero.mpr ht
    obtain ⟨z,hz,he⟩ := torus_kernel b hb _ hzero
    have pos : 0 < bump c w δ z t := by
      simp [bump, he, add_comm c, hd]
    refine ⟨t, ?_⟩
    rw [class_sum hw I 0 _ T hT]
    refine sum_pos' (fun _ _ => ite_nonneg (le_max_left _ _) le_rfl)
      ⟨z, hT z (bump_support hw pos.ne'), ?_⟩
    simpa [hz] using pos
  have period (a : 𝓞 E) (t u) (hu : quadPush M w u = quadPush M w t - y a) :
      classBump I c w δ 0 u = classBump I c w δ a t := by
    have hz : torus M (quad w t - emb a - quad w u) = 0 := by
      rw [torus_sub, torus_sub]
      exact sub_eq_zero.mpr hu.symm
    obtain ⟨z,hi',e⟩ := torus_kernel b hb _ hz
    exact class_translate I a z t u hi' e
  obtain ⟨B,hB,all⟩ := same_mean off hk y hy (classBump I c w δ) hc hn hp period
  refine ⟨B,hB,fun a => ?_⟩
  rw [← class_integral hw I a T hT]
  exact all a

end EveryGenus37.Bounds
