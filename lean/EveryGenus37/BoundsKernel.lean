import EveryGenus37.BoundsIdeal

/-! The kernel of the actual torus map consists of embedded ideal elements.
The converse inclusion is unnecessary for descending the test functions. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box MeasureTheory UnitAddTorus NumberField Module Finset
open scoped NumberField nonZeroDivisors Classical
attribute [local instance] Measure.Subtype.measureSpace segment_probability

variable {E : Type} [Field E] [NumberField E]

def emb (z : 𝓞 E) : Place E → ℝ := fun σ => (σ (z : E)).re

theorem emb_add (z y : 𝓞 E) : emb (z + y) = emb z + emb y := by
  ext σ
  simp [emb]

theorem emb_sub (z y : 𝓞 E) : emb (z - y) = emb z - emb y := by
  ext σ
  simp [emb]

theorem torus_sub {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (x y : ι → ℝ) :
    torus M (x - y) = torus M x - torus M y := by
  ext i
  simp [torus, coords, mul_sub, sum_sub_distrib]

variable [IsTotallyReal E]

theorem torus_kernel {I : Ideal (𝓞 E)}
    (b : Basis (Place E) ℚ E)
    (hb : ((I : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).restrictScalars ℤ =
      Submodule.span ℤ (Set.range b))
    (x : Place E → ℝ) (hx : torus (dualMatrix b) x = 0) :
    ∃ y : 𝓞 E, y ∈ I ∧ emb y = x := by
  have hint (i : Place E) : ∃ n : ℤ, (n : ℝ) = coords (dualMatrix b) x i := by
    have h : (coords (dualMatrix b) x i : UnitAddCircle) = 0 := congrFun hx i
    simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  choose n hn using hint
  have eq : (fun i => (n i : ℝ)) = (dualMatrix b).mulVec x := funext hn
  have mat : (primalMatrix b).mulVec (fun i => (n i : ℝ)) = x := by
    rw [eq, Matrix.mulVec_mulVec, mul_eq_one_comm.mp (dual_inverse b), Matrix.one_mulVec]
  have hm := lin_mem b n
  rw [← hb] at hm
  obtain ⟨y, hy, he⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 E)⁰ (I := I) (P := E)).mp hm
  refine ⟨y,hy,funext fun σ => ?_⟩
  change (y:E) = lin b n at he
  change (σ (y : E)).re = _
  rw [he, embed_lin, ← congrFun mat σ]
  change _ = ∑ i, (σ (b i)).re * (n i:ℝ)
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem push_quotient {ι : Type} [Fintype ι] {M : ι → ι → ℝ} {w : ι → ℝ}
    {K : ℝ} (off : OffZero (Measure.map (quadPush M w) volume) K) (hk : K < 1) :
    Topology.IsQuotientMap (quadPush M w) := by
  have hc := quad_cont M w
  apply hc.isClosedMap.isQuotientMap hc
  have hm := hc.aemeasurable (μ := volume)
  let μ := Measure.map (quadPush M w) volume
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have closed := (isCompact_range hc).isClosed
  have range : ∀ᵐ x ∂μ, x ∈ Set.range (quadPush M w) := ae_map_mem_range closed.measurableSet hm
  exact cover off hk closed range

end EveryGenus37.Bounds
