import Transfer.Short
import Transfer.Sew.SegmentVariation
import Transfer.Sew.SurfaceOrbitBallLift
import Transfer.Sew.SurfaceDeckCovering

open SystolicGrowth.Sewn Set Real
open scoped UpperHalfPlane ENNReal
namespace Transfer

def UnitLocal {M : Type*} [MetricSpace M] {a b : ℝ} (β : Icc a b → M) : Prop :=
  ∀ t : Icc a b, a < t.val → t.val < b → ∃ η > 0,
    ∀ u v : Icc a b, dist u t < η → dist v t < η →
      dist (β u) (β v) = |(u : ℝ) - (v : ℝ)|

theorem local_variation {M : Type*} [MetricSpace M] {a b : ℝ} (hab : a < b)
    {β : Icc a b → M} (hb : Continuous β) (hl : UnitLocal β) :
    eVariationOn β univ = ENNReal.ofReal (b-a) := by
  have he : eVariationOn β univ = eVariationOn (fun u : Icc a b => u.val) univ := by
    apply eVariationOn_Icc_subtype_eq_of_interior_locally_edist_eq hab _ _ hb continuous_subtype_val
    intro t hta htb
    obtain ⟨η,hη,he⟩ := hl t hta htb
    refine ⟨η,hη,fun u v hu hv => ?_⟩
    rw [edist_dist,edist_dist,he u v hu hv,Real.dist_eq]
  have hcomp := eVariationOn.comp_eq_of_monotoneOn (id : ℝ → ℝ)
    (t := univ) (fun t : Icc a b => (t : ℝ)) (fun _ _ _ _ h => h)
  have hi := (monotone_id.monotoneOn (univ : Set ℝ)).eVariationOn_eq (mem_univ a) (mem_univ b)
  rw [univ_inter] at hi
  rw [he]
  simp only [Function.comp_def,image_univ,Subtype.range_coe_subtype,ofPred_mem_eq,id_eq] at hcomp
  exact hcomp.trans hi

/-- The exact unit-speed specialization of the global midpoint-cosh
theorem on the hyperbolic plane. -/
def Midpoint : Prop :=
  ∀ {a b : ℝ} (hab : a < b) (α : Icc a b → ℍ), Continuous α → UnitLocal α →
    ∀ o : ℍ, 2 * cosh ((b-a)/2) * cosh (dist o (α ⟨(a+b)/2,by constructor <;> linarith⟩)) ≤
      cosh (dist o (α ⟨a,le_rfl,hab.le⟩)) + cosh (dist o (α ⟨b,hab.le,le_rfl⟩))

theorem chord_of_segment (mid : Midpoint) {h : ℕ} (X : ClosedHyperbolicSurface h)
    {a b r : ℝ} (hab : a < b) (hr : 0 < r) (hs : 4*r < X.systole)
    (β : Icc a b → X.Carrier) (hb : Continuous β) (hl : UnitLocal β)
    (v : Icc a b → ℍ) (hv : Continuous v)
    (hnear : ∀ t, dist (project X (v t)) (β t) ≤ 2*r) :
    ∃ d : Chord X (v ⟨a,le_rfl,hab.le⟩) (v ⟨b,hab.le,le_rfl⟩) (b-a) r,
      project X d.p = β ⟨a,le_rfl,hab.le⟩ ∧ project X d.q = β ⟨b,hab.le,le_rfl⟩ := by
  obtain ⟨α,hα,he,hd⟩ := track X (r := 2*r) (by linarith) v hv β hb hnear
  have hu : UnitLocal α := by
    intro t hta htb
    obtain ⟨η,hη,h₁⟩ := hl t hta htb
    obtain ⟨δ,hδ,h₂⟩ := X.continuous_lift_locally_dist_eq (by linarith) α hα β he t
    refine ⟨min η δ,lt_min hη hδ,?_⟩
    intro u w hx hy
    rw [h₂ u w (lt_min_iff.mp hx).2 (lt_min_iff.mp hy).2]
    exact h₁ u w (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1
  let s : Icc a b := ⟨a,le_rfl,hab.le⟩
  let t : Icc a b := ⟨b,hab.le,le_rfl⟩
  refine ⟨⟨α s,α t,hd s,hd t,?_,fun o => diameter _ _ _ _ (mid hab α hα hu o)⟩,he s,he t⟩
  have hc := eVariationOn.edist_le α (mem_univ s) (mem_univ t)
  rw [local_variation hab hα hu,edist_dist] at hc
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab.le)).mp hc

end Transfer
