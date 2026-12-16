import EveryGenus37.BoundsKernel

/-! Compactly supported smoothing and finite sums over residue classes.
The bump and hence the weight of an integer are independent of the ideal. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box MeasureTheory UnitAddTorus NumberField Module Finset
open scoped NumberField nonZeroDivisors Classical
attribute [local instance] Measure.Subtype.measureSpace segment_probability

variable {E : Type} [Field E] [NumberField E]

def bump (c w : Place E → ℝ) (δ : ℝ) (z : 𝓞 E) (t : Quad (Place E)) : ℝ :=
  max 0 (δ - ‖c + quad w t - emb z‖)

def inBox (c w : Place E → ℝ) (δ : ℝ) (z : 𝓞 E) : Prop :=
  ∀ σ, |emb z σ - c σ| < w σ + δ

theorem bump_cont (c w : Place E → ℝ) (δ : ℝ) (z : 𝓞 E) :
    Continuous (bump c w δ z) := by
  have h : Continuous (quad w) := by
    apply continuous_pi
    intro i
    simp only [quad, Pi.add_apply, diff]
    fun_prop
  unfold bump
  fun_prop

theorem bump_support {c w : Place E → ℝ} {δ : ℝ} {z : 𝓞 E} {t : Quad (Place E)}
    (hw : ∀ i, 0 < w i) (h : bump c w δ z t ≠ 0) : inBox c w δ z := by
  have hp : ‖c + quad w t - emb z‖ < δ := by
    by_contra! he
    exact h (max_eq_left (sub_nonpos.mpr he))
  intro σ
  have ht := (norm_le_pi_norm (c + quad w t - emb z) σ).trans_lt hp
  rw [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs] at ht
  have a := abs_lt.mp ht
  have b := abs_le.mp (quad_box hw t σ)
  rw [abs_lt]
  constructor <;> linarith

theorem box_finite [IsTotallyReal E] (c w : Place E → ℝ) (δ : ℝ) :
    {z : 𝓞 E | inBox c w δ z}.Finite := by
  have hin : Function.Injective (fun z : 𝓞 E => (z : E)) := fun _ _ h => Subtype.ext h
  refine Set.Finite.of_finite_image ?_ hin.injOn
  refine (Embeddings.finite_of_norm_le E ℂ (‖c‖ + ‖w‖ + δ)).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z.prop,fun σ => ?_⟩
  have he : ‖σ (z : E)‖ = |emb z σ| := by
    have e := (IsTotallyReal.complexEmbedding_isReal σ).coe_embedding_apply (z : E)
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact congrArg norm e.symm
  have a := norm_le_pi_norm c σ
  have b := norm_le_pi_norm w σ
  rw [Real.norm_eq_abs] at a b
  rw [he, abs_le]
  have h := abs_lt.mp (hz σ)
  constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).2]

def localWeight (c w : Place E → ℝ) (δ : ℝ) (z : 𝓞 E) : ℝ :=
  ∫ t, bump c w δ z t

def classBump (I : Ideal (𝓞 E)) (c w : Place E → ℝ) (δ : ℝ) (a : 𝓞 E)
    (t : Quad (Place E)) : ℝ :=
  ∑' z : 𝓞 E, if z - a ∈ I then bump c w δ z t else 0

theorem class_sum {c w : Place E → ℝ} {δ : ℝ} (hw : ∀ i, 0 < w i)
    (I : Ideal (𝓞 E)) (a : 𝓞 E) (t : Quad (Place E))
    (T : Finset (𝓞 E)) (hT : ∀ z, inBox c w δ z → z ∈ T) :
    classBump I c w δ a t = ∑ z ∈ T, if z - a ∈ I then bump c w δ z t else 0 := by
  apply tsum_eq_sum
  intro z hz
  have h : bump c w δ z t = 0 := by
    by_contra he
    exact hz (hT z (bump_support hw he))
  simp [h]

theorem class_translate {c w : Place E → ℝ} {δ : ℝ} (I : Ideal (𝓞 E)) (a y : 𝓞 E)
    (t u : Quad (Place E)) (hy : y ∈ I) (e : emb y = quad w t - emb a - quad w u) :
    classBump I c w δ 0 u = classBump I c w δ a t := by
  unfold classBump
  conv_rhs => rw [← (Equiv.addRight (a+y)).tsum_eq]
  refine tsum_congr fun z => ?_
  have he : z + (a+y) - a = z+y := by abel
  have hi : z+y ∈ I ↔ z ∈ I :=
    ⟨fun h => by simpa using I.sub_mem h hy, fun h => I.add_mem h hy⟩
  simp only [Equiv.coe_addRight, sub_zero, he, hi]
  have he' : c + quad w t - emb (z + (a+y)) = c + quad w u - emb z := by
    rw [emb_add, emb_add, e]
    abel
  simp only [bump, he']

end EveryGenus37.Bounds
