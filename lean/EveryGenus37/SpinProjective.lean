import EveryGenus37.SpinDifferential
import Transfer.Sew.HalfPlaneProjectiveHolonomy
import Transfer.Sew.UpperHalfPlaneHadamard
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! A deck transformation between two points of a common fibre is
holomorphic, for either global orientation of the local similarity.
The Cayley disk classification then represents it by a real matrix. -/

open Set Topology Filter SystolicGrowth.Sewn
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace EveryGenus37.Spin.Differential
noncomputable section
variable {M ι : Type} {F : ℍ → M} (P : Differential F ι)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

include P

theorem deck_holomorphic {f : ℍ → ℍ} (hf : Continuous f) (he : ∀ x, F (f x) = F x) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f := by
  obtain ⟨σ,_,hs⟩ := P.orientation
  let g (x : ℂ) : ℂ := f (UpperHalfPlane.ofComplex x)
  have h (z : ℍ) : DifferentiableAt ℂ g (z:ℂ) := by
    obtain ⟨i,hi⟩ := P.cover z
    have hj : F (f z) ∈ P.region i := by rwa [he]
    let d := σ.symm (P.T i z 1 / P.T i (f z) 1)
    let D := d • ContinuousLinearMap.id ℂ ℂ
    have hD : P.T i (f z) ∘L D.restrictScalars ℝ = P.T i z := by
      ext1 v
      change P.T i (f z) (d * v) = _
      rw [hs _ _ hj,hs _ _ hi,map_mul,show σ d = _ from σ.apply_symm_apply _]
      have hn := P.nz hj
      field_simp
    let r (x : ℂ) := P.read i (F (UpperHalfPlane.ofComplex x))
    have hrg : HasFDerivAt r (P.T i (f z)) (g (z:ℂ)) := by
      simp only [g, UpperHalfPlane.ofComplex_apply]
      exact P.deriv _ _ hj
    have hinj := LinearMap.ker_eq_bot.mpr
      (show Function.Injective (P.T i (f z)).toLinearMap from (P.conformal i _ hj).injective)
    have hc : ContinuousAt g (z:ℂ) :=
      (UpperHalfPlane.continuous_coe.comp hf).continuousAt.comp
        (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) z.im_pos).continuousAt
    have hr : HasFDerivAt r (P.T i (f z) ∘L D.restrictScalars ℝ) (z:ℂ) := by
      rw [hD]
      exact P.deriv _ _ hi
    have hgr : r ∘ g =ᶠ[𝓝 (z:ℂ)] r := by
      filter_upwards with x
      simp only [Function.comp_apply,r,g,UpperHalfPlane.ofComplex_apply,he]
    have hg := HasFDerivAt.of_comp_of_isEmbedding hc hrg
      (LinearMap.isClosedEmbedding_of_injective hinj).isEmbedding hr hgr
    exact (hasFDerivAt_of_restrictScalars ℝ hg (show D.restrictScalars ℝ = _ from rfl)).differentiableAt
  have hreading : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.im} := by
    apply DifferentiableOn.analyticOnNhd ?_ UpperHalfPlane.isOpen_upperHalfPlaneSet
    intro z hz
    exact (h ⟨z,hz⟩).differentiableWithinAt
  have hcoe : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun p : ℍ => (f p : ℂ)) := by
    intro p
    apply UpperHalfPlane.contMDiffAt_iff.mpr
    exact (hreading (p : ℂ) p.im_pos).contDiffAt
  intro p
  have h' := (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) (f p).im_pos).comp p (hcoe p)
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using h'

variable [TopologicalSpace M]

theorem transitive (cov : IsCoveringMap F) (x y : ℍ) (hxy : F x = F y) :
    ∃ A : SL(2,ℝ), (∀ z : ℍ, F (A • z) = F z) ∧ A • x = y := by
  let p : C(ℍ,M) := ⟨F,cov.continuous⟩
  obtain ⟨f,⟨hx,hf⟩,_⟩ := cov.existsUnique_continuousMap_lifts p x y hxy.symm
  obtain ⟨g,⟨hy,hg⟩,_⟩ := cov.existsUnique_continuousMap_lifts p y x hxy
  have fg : f ∘ g = id :=
    cov.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
      (funext fun z => (congrFun hf (g z)).trans (congrFun hg z)) y (by simp [hx,hy])
  have gf : g ∘ f = id :=
    cov.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id
      (funext fun z => (congrFun hg (f z)).trans (congrFun hf z)) x (by simp [hx,hy])
  let e : AnalyticHalfPlaneAutomorphism := {
    toEquiv := ⟨f,g,congrFun gf,congrFun fg⟩
    contMDiff_toFun := P.deck_holomorphic f.continuous (congrFun hf)
    contMDiff_invFun := P.deck_holomorphic g.continuous (congrFun hg) }
  obtain ⟨A,hA⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2,ℝ)) (halfPlaneProjective e)
  have h (z : ℍ) : A • z = f z := by
    change (QuotientGroup.mk' (Subgroup.center SL(2,ℝ)) A : PSL(2,ℝ)) • z = e z
    rw [hA,halfPlaneProjective_smul]
  exact ⟨A,fun z => by rw [h]; exact congrFun hf z,(h x).trans hx⟩

end
end EveryGenus37.Spin.Differential
