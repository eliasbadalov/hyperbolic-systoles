import EveryGenus37.BanksNear
import EveryGenus37.BanksChart
import EveryGenus37.BanksSector

/-! A closed pair of half disks descends to an actual open chart when
the two lifts meet exactly on their shared real diameter. -/

open Set Metric Topology Density
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

def halfDisc (R : ℝ) (upper : Bool) : Set (Disc R) :=
  {z | if upper then 0 ≤ z.val.im else z.val.im ≤ 0}

abbrev halfPt {R : ℝ} {upper : Bool} (z : halfDisc R upper) := z.val.val

theorem halfPt_norm {R : ℝ} {upper : Bool} (z : halfDisc R upper) : ‖halfPt z‖ ≤ R := by
  simpa only [mem_closedBall,dist_zero_right] using z.val.property

theorem halfPt_cont {R : ℝ} {upper : Bool} :
    Continuous (halfPt : halfDisc R upper → ℂ) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem halfPt_ext {R : ℝ} {upper : Bool} {x y : halfDisc R upper} (h : halfPt x = halfPt y) :
    x = y := Subtype.ext (Subtype.ext h)

variable {p q : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L R : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}

theorem Develops.mono {proj : C(Sheet X a L,Z)} {e : OpenPartialHomeomorph Z ℂ}
    {S T : Set ℂ} {w : Frames} {t : ℝ} {d : Bool} {m : ℕ}
    (h : Develops proj e T w t d m) (hs : S ⊆ T) : Develops proj e S w t d m := by
  obtain ⟨f,hf,hf'⟩ := h
  exact ⟨⟨fun z => f ⟨z,hs z.property⟩,
    f.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
    fun z => hf ⟨z,hs z.property⟩, fun z => hf' ⟨z,hs z.property⟩⟩

theorem half_chart {upper d : Bool} {t r : ℝ} {m : ℕ} {w : Frames}
    {proj : C(Sheet X a L,Z)} {e : OpenPartialHomeomorph Z ℂ}
    {f : C(halfDisc R upper, Sheet X a L)} {u : C(Disc R,Z)}
    (h1 : ∀ z, (f z).val.1 = diskPoint w t d (halfPt z ^ m))
    (h2 : ∀ z : halfDisc R upper, u z.val = proj (f z))
    (h3 : ∀ z : Disc R, ‖z.val‖ < r → e.symm z.val = u z)
    (hr : r ≤ R) : Develops proj e (semi r upper) w t d m := by
  let j := fun z : semi r upper =>
    (⟨⟨z.val,ball_subset_closedBall (ball_subset_ball hr z.property.1)⟩,z.property.2⟩ :
      halfDisc R upper)
  have hc : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact ⟨⟨f ∘ j,f.continuous.comp hc⟩,fun z => (h2 (j z)).symm.trans
    (h3 (j z).val (by simpa only [mem_ball,dist_zero_right] using z.property.1)).symm,
    fun z => h1 (j z)⟩

theorem double_chart [Finite ι] {d : Bool} {t : ℝ} {m : ℕ}
    (i : ι) (u : AddCircle L) (hR : 0 < R)
    (f : C(halfDisc R true, Sheet X a L))
    (g : C(halfDisc R false, Sheet Y b L))
    (hf : ∀ z, (f z).val.1 = diskPoint (a i) t d (halfPt z ^ m))
    (hg : ∀ z, (g z).val.1 = diskPoint (b i) t d (halfPt z ^ m))
    (s : ℂ → AddCircle L)
    (haxis : ∀ z, (halfPt z).im = 0 → f z = boundaryMany hL ha (i,1) (s (halfPt z)))
    (hf0 : f ⟨origin hR,show (0:ℝ) ≤ 0 from le_rfl⟩ = boundaryMany hL ha (i,1) u)
    (hf' : range f ∈ 𝓝 (boundaryMany hL ha (i,1) u))
    (hg' : range g ∈ 𝓝 (boundaryMany hL hb (i,1) (-u)))
    (hfi : Function.Injective (fun z => fromLeft hL ha hb (f z)))
    (hgi : Function.Injective (fun z => fromRight hL ha hb (g z)))
    (hfg : ∀ x y, fromLeft hL ha hb (f x) = fromRight hL ha hb (g y) ↔ halfPt x = halfPt y) :
    ∃ (e : OpenPartialHomeomorph (Sewn hL ha hb) ℂ) (r : ℝ), 0 < r ∧ r < R ∧
      e.target = ball 0 r ∧ seam hL ha hb i u ∈ e.source ∧ e (seam hL ha hb i u) = 0 ∧
      Develops (fromLeft hL ha hb) e (semi r true) (a i) t d m ∧
      Develops (fromRight hL ha hb) e (semi r false) (b i) t d m ∧
      ∀ z ∈ e.target, z.im = 0 → e.symm z = seam hL ha hb i (s z) := by
  let : T2Space (Sewn hL ha hb) := sewn_t2 hL ha hb
  have hS : IsClosed (halfDisc R true) :=
    isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  have hT : IsClosed (halfDisc R false) :=
    isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const
  have hc : halfDisc R true ∪ halfDisc R false = univ :=
    eq_univ_of_forall (fun z => le_total 0 z.val.im)
  obtain ⟨v,hv,hv'⟩ := glue_two hS hT hc ((fromLeft hL ha hb).comp f)
    ((fromRight hL ha hb).comp g) (fun z x y => (hfg ⟨z,x⟩ ⟨z,y⟩).mpr rfl)
  change ∀ x : halfDisc R true, v x.val = fromLeft hL ha hb (f x) at hv
  change ∀ x : halfDisc R false, v x.val = fromRight hL ha hb (g x) at hv'
  have hi : Function.Injective v := by
    intro x y he
    rcases le_total 0 x.val.im with hx|hx <;> rcases le_total 0 y.val.im with hy|hy
    · exact congrArg Subtype.val (hfi (show fromLeft hL ha hb (f ⟨x,hx⟩) =
        fromLeft hL ha hb (f ⟨y,hy⟩) from (hv ⟨x,hx⟩).symm.trans (he.trans (hv ⟨y,hy⟩))))
    · exact Subtype.ext ((hfg ⟨x,hx⟩ ⟨y,hy⟩).mp
        ((hv ⟨x,hx⟩).symm.trans (he.trans (hv' ⟨y,hy⟩))))
    · exact Subtype.ext ((hfg ⟨y,hy⟩ ⟨x,hx⟩).mp
        ((hv ⟨y,hy⟩).symm.trans (he.symm.trans (hv' ⟨x,hx⟩)))).symm
    · exact congrArg Subtype.val (hgi (show fromRight hL ha hb (g ⟨x,hx⟩) =
        fromRight hL ha hb (g ⟨y,hy⟩) from (hv' ⟨x,hx⟩).symm.trans (he.trans (hv' ⟨y,hy⟩))))
  have he : v (origin hR) = seam hL ha hb i u :=
    (hv ⟨origin hR,show (0:ℝ) ≤ 0 from le_rfl⟩).trans ((congrArg (fromLeft hL ha hb) hf0).trans
      (left_bank hL ha hb i 1 u))
  have ho : range v ∈ 𝓝 (v (origin hR)) := by
    rw [he]
    apply seam_nhds
    · apply Filter.mem_of_superset hf'
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val,hv x⟩
    · apply Filter.mem_of_superset hg'
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val,hv' x⟩
  obtain ⟨e,r,hr,hrR,het,hes,hs,ht⟩ := chart_of_disc hR v hi ho
  rw [he] at hs ht
  refine ⟨e,r,hr,hrR,het,hs,ht,half_chart hf hv hes hrR.le,half_chart hg hv' hes hrR.le,?_⟩
  intro z hz hi
  rw [het] at hz
  let x : halfDisc R true := ⟨⟨z,ball_subset_closedBall (ball_subset_ball hrR.le hz)⟩,hi.ge⟩
  have hx : ‖x.val.val‖ < r := by simpa only [mem_ball,dist_zero_right] using hz
  exact (hes x.val hx).trans ((hv x).trans ((congrArg (fromLeft hL ha hb)
    (haxis x hi)).trans (left_bank hL ha hb i 1 (s z))))

end EveryGenus37.Banks
