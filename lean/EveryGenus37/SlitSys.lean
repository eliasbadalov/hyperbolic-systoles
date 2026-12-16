import EveryGenus37.SlitBudget
import Transfer.Sew.HyperbolicMetricSegments
import Mathlib.Topology.Homotopy.Lifting

/-!
A local comparison with arbitrarily small multiplicative slack suffices
for a non-strict systole bound. The short deck segment has positive slack.
A null homotopy in the marked target would force its lifted endpoints to
coincide, contradicting the free action.
-/

open Set Density
open scoped UpperHalfPlane unitInterval
noncomputable section
namespace EveryGenus37.Slit

variable {Z : Type*} [TopologicalSpace Z] {F : C(ℍ,Z)} {D : Edges (@id Z)}

theorem global_budget (h : LocalBudget D F) {ε : ℝ} (he : 0 < ε) (x y : ℍ) :
    Budget D (reference F x y) ((1+ε)*dist x y) := by
  obtain ⟨α,hα,pos,h0,h1,_,hd⟩ := SystolicGrowth.Sewn.exists_hyperbolic_constantSpeed_segment x y
  let p (t : I) := UpperHalfPlane.ofComplex (α (t:ℝ))
  have hc : Continuous p := by
    have e : p = (fun t : I => (⟨α t,pos t⟩ : ℍ)) :=
      funext fun t => UpperHalfPlane.ofComplex_apply_of_im_pos (pos t)
    rw [e]
    exact Continuous.upperHalfPlaneMk (hα.continuous.comp continuous_subtype_val)
      (fun t : I => pos t)
  have hs : p 0 = x := by
    change UpperHalfPlane.ofComplex (α 0) = x
    rw [h0,UpperHalfPlane.ofComplex_apply]
  have ht : p 1 = y := by
    change UpperHalfPlane.ofComplex (α 1) = y
    rw [h1,UpperHalfPlane.ofComplex_apply]
  exact segment_budget h he ⟨⟨p,hc⟩,hs,ht⟩ fun s t => hd s t

theorem reference_endpoints (cov : IsCoveringMap F) {x y : ℍ} (he : F y = F x)
    (h : (reference F x y).cast rfl he.symm = Path.Homotopic.Quotient.refl (F x)) :
    y = x := by
  have hrel : (F.comp (affine x y).toContinuousMap).HomotopicRel
      (F.comp (ContinuousMap.const I x)) {0,1} :=
    Path.Homotopic.Quotient.exact h
  have hbase : ∃ t ∈ ({0,1} : Set I), (affine x y).toContinuousMap t = ContinuousMap.const I x t :=
    ⟨0,Or.inl rfl,(affine x y).source⟩
  have lift := (cov.homotopicRel_iff_comp hbase).mpr hrel
  exact (affine x y).target.symm.trans (lift.fst_eq_snd (show (1:I) ∈ ({0,1} : Set I)
    from Or.inr rfl))

theorem dist_of_local_budget {L : ℝ} (cov : IsCoveringMap F) (h : LocalBudget D F)
    (hc : ∀ n, Contracts D L n) {x y : ℍ} (he : F x = F y) (hne : x ≠ y) :
    L ≤ dist x y := by
  by_contra! hlt
  have hpos : 0 < dist x y := dist_pos.mpr hne
  obtain ⟨a,ha,hb⟩ := exists_between ((one_lt_div hpos).mpr hlt)
  have hh := (global_budget h (sub_pos.mpr ha) x y).cast rfl he
  rw [show 1 + (a - 1) = a by ring] at hh
  obtain ⟨n,d,hd,w⟩ := hh
  have hnull := hc n w (hd.trans_lt ((lt_div_iff₀ hpos).mp hb))
  exact hne (reference_endpoints cov he.symm hnull).symm

theorem sys_of_local_budget {g : ℕ} {L : ℝ} (X : Surface g) (hg : 0 < g)
    (cov : IsCoveringMap F) (deck : ∀ (γ : X.Γ) (x : ℍ), F (γ • x) = F x)
    (h : LocalBudget D F) (hc : ∀ n, Contracts D L n) : L ≤ sys X := by
  refine le_csInf (displacements_nonempty X hg) ?_
  rintro _ ⟨γ,hγ,x,rfl⟩
  exact dist_of_local_budget cov h hc (deck γ x).symm (fun e => hγ (X.free γ x e.symm))

end EveryGenus37.Slit

