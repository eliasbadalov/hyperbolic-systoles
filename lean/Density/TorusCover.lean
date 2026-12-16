import Density.TorusPoly
import Density.Packing

open MeasureTheory UnitAddTorus Finset
open scoped Classical
noncomputable section
namespace Density.Box

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

theorem continuous_mean {X B : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B] [SecondCountableTopology B]
    (μ : Measure X) [IsFiniteMeasure μ] : Continuous (fun f : C(X,B) => ∫ x, f x ∂μ) := by
  have h := (continuous_integral (μ := μ) (G := B)).comp
    (ContinuousMap.toLp (E := B) 1 μ ℝ).continuous
  exact h.congr fun f => integral_congr_ae (f.coeFn_toLp (p := 1) (𝕜 := ℝ) μ)

theorem continuous_bound {μ : Measure (UnitAddTorus ι)} [IsProbabilityMeasure μ] {K : ℝ}
    (h : OffZero μ K) (f : C(UnitAddTorus ι,ℂ)) :
    ‖(∫ z, f z ∂μ) - ∫ z, f z ∂haar ι‖ ≤ K * ∫ z, ‖f z‖ ∂haar ι := by
  let S : Set C(UnitAddTorus ι,ℂ) := {g |
    ‖(∫ z, g z ∂μ) - ∫ z, g z ∂haar ι‖ ≤ K * ∫ z, ‖g z‖ ∂haar ι}
  have hc : IsClosed S := by
    let n : C(ℂ,ℝ) := ⟨norm,continuous_norm⟩
    apply isClosed_le ((continuous_mean μ).sub (continuous_mean (haar ι))).norm
    exact continuous_const.mul ((continuous_mean (haar ι)).comp n.continuous_postcomp)
  have hs : (Submodule.span ℂ (Set.range (@mFourier ι _)) : Set C(UnitAddTorus ι,ℂ)) ⊆ S := by
    intro g hg
    exact poly_bound h g hg
  refine closure_minimal hs hc (a := f) ?_
  rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
  exact Submodule.mem_top

/-- All of the torus is covered once the nontrivial character moments
have total absolute mass strictly below one. -/
theorem cover {μ : Measure (UnitAddTorus ι)} [IsProbabilityMeasure μ] {K : ℝ}
    (h : OffZero μ K) (hk : K < 1) {S : Set (UnitAddTorus ι)}
    (hS : IsClosed S) (hs : ∀ᵐ x ∂μ, x ∈ S) (z : UnitAddTorus ι) : z ∈ S := by
  by_contra hz
  obtain ⟨f,hf,hz',hb⟩ := exists_continuous_zero_one_of_isClosed
    hS (isClosed_singleton (x := z)) (Set.disjoint_singleton_right.mpr hz)
  have hfn : 0 ≤ (fun x => f x) := fun x => (hb x).1
  have hp : 0 < ∫ x, f x ∂haar ι :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hfn (show f z ≠ 0 by rw [show f z = 1 from hz' rfl]; norm_num)
  have hzero : (∫ x, f x ∂μ) = 0 := by
    rw [← integral_zero (α := UnitAddTorus ι) (G := ℝ) (μ := μ)]
    exact integral_congr_ae (hs.mono fun _ hx => hf hx)
  let g : C(UnitAddTorus ι,ℂ) := ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩
  have hg := continuous_bound h g
  have hgn (x) : ‖g x‖ = f x := by
    rw [show g x = (f x:ℂ) from rfl, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb x).1]
  simp only [hgn] at hg
  change ‖(∫ x, (f x:ℂ) ∂μ) - ∫ x, (f x:ℂ) ∂haar ι‖ ≤ _ at hg
  rw [integral_complex_ofReal,integral_complex_ofReal,hzero,Complex.ofReal_zero,zero_sub,
    norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hg
  exact (mul_lt_of_lt_one_left hp hk).not_ge hg

theorem cover_of_separation [Nonempty ι] {μ : Measure (UnitAddTorus ι)}
    [IsProbabilityMeasure μ] (x y : (ι → ℤ) → ι → ℝ) (H : ℝ)
    (hH : 2 * 4^Fintype.card ι < H)
    (hz : ∀ a ≠ 0, H ≤ ∏ i, |x a i|)
    (hd : ∀ a b, a ≠ b → H ≤ ∏ i, |x a i - x b i|)
    (hy : ∀ a i, 0 ≤ y a i) (hu : ∀ a i, y a i ≤ 1)
    (ht : ∀ a i, 4*(x a i)^2*y a i ≤ 1)
    (hm : ∀ a, ‖moment μ a‖ = ∏ i, y a i)
    {S : Set (UnitAddTorus ι)} (hS : IsClosed S) (hs : ∀ᵐ z ∂μ, z ∈ S)
    (z : UnitAddTorus ι) : z ∈ S := by
  have hpos : 0 < H := lt_trans (by positivity) hH
  refine cover (μ := μ) ?_ ((div_lt_one hpos).mpr hH) hS hs z
  intro s h
  simp only [hm]
  apply (le_div_iff₀ hpos).mpr
  exact dyadic s x y H hpos (fun a ha => hz a (fun e => h (e ▸ ha)))
    (fun a _ b _ => hd a b) hy hu ht

end Density.Box
