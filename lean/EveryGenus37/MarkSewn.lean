import EveryGenus37.MeasuredSections
import EveryGenus37.SlitSys

open Set MeasureTheory Density
open scoped MatrixGroups UpperHalfPlane
namespace EveryGenus37

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [CompactSpace M]

/-- **Math.** A full lift of the deck group, a local area law and short
path comparison determine both the marking and the systole. -/
theorem mark_sewn {F : C(ℍ,M)} {μ : Measure M} {g : ℕ} {L : ℝ} (hL : 0 < L)
    (h : LocalArea F μ) (ha : (μ univ).toReal = 4 * Real.pi * ((g:ℝ)-1))
    (cov : IsCoveringMap F) (hs : Function.Surjective F) (Γ : Subgroup SL(2,ℝ))
    (hdeck : ∀ γ : Γ, ∀ x : ℍ, F (γ • x) = F x)
    (hfull : ∀ x y, F x = F y → ∃ γ : Γ, γ • x = y)
    (hfree : ∀ γ : Γ, ∀ x : ℍ, γ • x = x → γ = 1)
    {D : Slit.Edges (@id M)} (hb : Slit.LocalBudget D F) (hc : ∀ n, Slit.Contracts D L n) :
    ∃ Z : Surface g, L ≤ sys Z := by
  have lower (γ : Γ) (hγ : γ ≠ 1) (x : ℍ) : L ≤ dist x (γ • x) :=
    Slit.dist_of_local_budget cov hb hc (hdeck γ x).symm (fun e => hγ (hfree γ x e.symm))
  have hcompact := compact_from_cover cov hs Γ hfull
  have ht : 0 < L/2 := half_pos hL
  have hd : IsDiscrete (Γ : Set SL(2,ℝ)) := by
    apply isDiscrete_iff_discreteTopology.mpr
    change DiscreteTopology Γ
    apply discreteTopology_of_isOpen_singleton_one
    have heq : ({1} : Set Γ) = {γ : Γ | dist UpperHalfPlane.I
        ((γ : SL(2, ℝ)) • UpperHalfPlane.I) < L} := by
      ext γ
      change γ = 1 ↔ dist UpperHalfPlane.I (γ • UpperHalfPlane.I) < L
      constructor
      · rintro rfl
        simpa using hL
      · intro h
        by_contra hγ
        exact (not_lt_of_ge (lower γ hγ _)) h
    rw [heq]
    exact isOpen_lt (continuous_const.dist (continuous_subtype_val.smul continuous_const))
      continuous_const
  obtain ⟨m,S,hm,⟨mk⟩,hS,hv⟩ := surface_area Γ hcompact
    ⟨L/2,ht,fun γ hγ x => lt_of_lt_of_le (half_lt_self hL) (lower γ hγ x)⟩
  let U : SystolicGrowth.UnmarkedQuotient 0 := ⟨Γ,hd,hfree,hcompact⟩
  let : Countable Γ := U.countable
  obtain ⟨A,hA,hμ⟩ := local_fundamental h Γ hdeck hfull hfree
  rw [hS.measure_eq hA,hμ,ha] at hv
  have he : g = m := by
    have heq := mul_left_cancel₀ (by positivity : (4:ℝ)*Real.pi ≠ 0) hv
    exact_mod_cast (show (g : ℝ) = (m : ℝ) by linarith)
  subst m
  let Z : Surface g := ⟨Γ,hd,hfree,hcompact,by infer_instance,mk⟩
  exact ⟨Z,Slit.sys_of_local_budget Z (by omega) cov hdeck hb hc⟩

end EveryGenus37
