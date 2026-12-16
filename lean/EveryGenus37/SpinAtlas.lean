import EveryGenus37.UniformSpeed
import EveryGenus37.SpinDifferential

/-! From coordinate square roots on the base to the derivative of an
actual metric covering. This step needs no choice of its orientation. -/
open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory
open scoped Manifold Topology ContDiff UpperHalfPlane
noncomputable section
namespace EveryGenus37.Spin

variable {M ι : Type} [TopologicalSpace M]

def HasRoots (e : ι → OpenPartialHomeomorph M ℂ) : Prop :=
  ∃ c : ι → ι → M → ℂ,
    (∀ i j, ContinuousOn (c i j) ((e i).source ∩ (e j).source)) ∧
    (∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
      HasDerivAt ((e i).symm.trans (e j)) (c i j x ^ 2) (e i x)) ∧
    (∀ i j k x, x ∈ (e i).source → x ∈ (e j).source → x ∈ (e k).source →
      c j k x * c i j x = c i k x)

theorem HasRoots.reindex {e : ι → OpenPartialHomeomorph M ℂ} (h : HasRoots e)
    {κ : Type} (j : κ → ι) : HasRoots (e ∘ j) := by
  obtain ⟨c,hc,hd,hm⟩ := h
  exact ⟨fun i k => c (j i) (j k),fun i k => hc _ _,fun i k => hd _ _,fun i k l => hm _ _ _⟩

variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] [MeasurableSpace M]
  {P : Background M} {u : M → ℝ} {F : ℍ → M}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem differential (hs : HasRoots (fun i => (P.patch i).chart))
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F) (hiso : P.PullsBack u F) :
    Nonempty (Differential F M) := by
  obtain ⟨c,hc,hd,hm⟩ := hs
  let e (i : M) := (P.patch i).chart
  let U (i : M) := (P.patch i).region
  let f (i : M) (x : ℂ) := e i (F (UpperHalfPlane.ofComplex x))
  let T (i : M) (z : ℍ) := fderiv ℝ (f i) (z:ℂ)
  have mem (i : M) {x : M} (hx : x ∈ U i) : x ∈ (e i).source :=
    (P.patch i).region_subset hx
  have deriv (i : M) (z : ℍ) (h : F z ∈ U i) :
      HasFDerivAt (f i) (T i z) (z:ℂ) ∧ IsConformalMap (T i z) := by
    let Q := P.patch i
    obtain ⟨S,hS,hv⟩ := Background.speed hF hiso Q z h
    have ht : T i z = S := hS.hasFDerivAt.fderiv
    rw [ht]
    have hp := Q.coefficient_pos _ (Q.chart.map_source (mem i h))
    exact ⟨hS.hasFDerivAt,conformal_of_speed S (mul_pos (Real.exp_pos _) hp)
      (inv_pos.mpr z.im_pos) hv⟩
  have smooth (i : M) (z : ℍ) (h : F z ∈ U i) : ContDiffAt ℝ ∞ (f i) (z:ℂ) := by
    have he : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (e i) (F z) :=
      (contMDiffOn_of_mem_maximalAtlas (P.patch i).chart_mem).contMDiffAt
        ((e i).open_source.mem_nhds (mem i h))
    have heF : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (e i ∘ F) (UpperHalfPlane.ofComplex (z:ℂ)) := by
      rw [UpperHalfPlane.ofComplex_apply]
      exact he.comp z (hF z)
    exact contMDiffAt_iff_contDiffAt.mp (heF.comp (z:ℂ)
      (upperHalfPlane_ofComplex_contMDiffAt_real z.im_pos))
  refine ⟨⟨U,fun i => e i,fun i => (P.patch i).region_open.preimage hF.continuous,
    fun z => ⟨F z,P.mem _⟩,T,?_,fun i z h => (deriv i z h).1,
    fun i z h => (deriv i z h).2,c,?_,?_,?_⟩⟩
  · intro i z hz
    have h := ((smooth i z hz).fderiv_right (show (0 : ℕ∞ω) + 1 ≤ ∞ by simp)).continuousAt
    exact (h.comp UpperHalfPlane.continuous_coe.continuousAt).continuousWithinAt
  · intro i j
    exact (hc i j).comp hF.continuous.continuousOn fun _ h => ⟨mem i h.1,mem j h.2⟩
  · intro i j z hi hj v
    let g := (e i).symm.trans (e j)
    have h : HasDerivAt g (c i j (F z) ^ 2) (f i z) := by
      simp only [f,UpperHalfPlane.ofComplex_apply]
      exact hd i j _ (mem i hi) (mem j hj)
    have he : f j =ᶠ[𝓝 (z:ℂ)] g ∘ f i := by
      have hpre := hF.continuous.continuousAt.comp
        (upperHalfPlane_ofComplex_contMDiffAt_real z.im_pos).continuousAt
      have hx : F (UpperHalfPlane.ofComplex (z:ℂ)) ∈ (e i).source := by
        rw [UpperHalfPlane.ofComplex_apply]
        exact mem i hi
      filter_upwards [hpre ((e i).open_source.mem_nhds hx)] with x hx'
      exact congrArg (e j) ((e i).left_inv hx').symm
    have eq := (((h.hasFDerivAt.restrictScalars ℝ).comp (z:ℂ) (deriv i z hi).1).congr_of_eventuallyEq
      he).unique (deriv j z hj).1
    rw [mul_comm]
    exact DFunLike.congr_fun eq v
  · exact fun i j k z hi hj hk => hm _ _ _ _ (mem i hi) (mem j hj) (mem k hk)

end EveryGenus37.Spin
