import EveryGenus37.BanksTip
import EveryGenus37.BanksConnected

/-! Away from the bank circles the quotient has the original ordinary
hyperbolic disk charts. The two open sides have disjoint images. -/

open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

variable {p q : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}

theorem sewn_nhds [Finite ι] {z : Sewn hL ha hb} {U : Set (Sewn hL ha hb)}
    (hl : ∀ x, fromLeft hL ha hb x = z → fromLeft hL ha hb ⁻¹' U ∈ 𝓝 x)
    (hr : ∀ y, fromRight hL ha hb y = z → fromRight hL ha hb ⁻¹' U ∈ 𝓝 y) :
    U ∈ 𝓝 z := by
  let : Fact (0 < L) := ⟨hL⟩
  apply (sewing hL ha hb).joined_nhds
  · intro x hx
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective x
    exact down_nhds (x := u) (hl u hx)
  · intro y hy
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective y
    exact down_nhds (x := v) (hr v hy)

theorem left_nhds [Finite ι] {x : Sheet X a L} {U : Set (Sewn hL ha hb)}
    (hx : x.val.1 ∉ cuts (translates X a) L)
    (h : fromLeft hL ha hb ⁻¹' U ∈ 𝓝 x) : U ∈ 𝓝 (fromLeft hL ha hb x) := by
  let : Fact (0 < L) := ⟨hL⟩
  apply (sewing hL ha hb).joined_nhds
  · intro u hu
    have he : u = down X a L x := (sewing hL ha hb).inclL_injective hu
    rw [he]
    exact down_nhds h
  · intro v hv
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective v
    exact (hx ((left_on_cut hL ha hb x).mpr ⟨y,hv⟩)).elim

theorem right_nhds [Finite ι] {y : Sheet Y b L} {U : Set (Sewn hL ha hb)}
    (hy : y.val.1 ∉ cuts (translates Y b) L)
    (h : fromRight hL ha hb ⁻¹' U ∈ 𝓝 y) : U ∈ 𝓝 (fromRight hL ha hb y) := by
  let : Fact (0 < L) := ⟨hL⟩
  apply (sewing hL ha hb).joined_nhds
  · intro u hu
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective u
    exact (hy ((right_on_cut hL ha hb y).mpr ⟨x,hu⟩)).elim
  · intro v hv
    have he : v = down Y b L y := (sewing hL ha hb).inclR_injective hv
    rw [he]
    exact down_nhds h

theorem outside_chart [T2Space Z] (hL : 0 < L) (hX : L ≤ sys X)
    (sa : Spaced (translates X a) L) (proj : C(Sheet X a L,Z)) (x : Sheet X a L)
    (hx : x.val.1 ∉ cuts (translates X a) L)
    (hn : ∀ U : Set Z, proj ⁻¹' U ∈ 𝓝 x → U ∈ 𝓝 (proj x))
    (he : ∀ y z, proj y = proj z → down X a L y = down X a L z) :
    ∃ (e : OpenPartialHomeomorph Z ℂ) (r : ℝ) (w : Frames), 0 < r ∧ r < 1 ∧
      e.target = ball 0 r ∧ proj x ∈ e.source ∧ e (proj x) = 0 ∧
      Develops proj e (ball 0 r) w 0 false 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ r → nearCenter L w 0 false z ∧
        diskPoint w 0 false z ∉ cuts (translates X a) L := by
  obtain ⟨w,hw⟩ := MulAction.exists_smul_eq Frames (vertical 0) x.val.1
  change path w 0 = x.val.1 at hw
  have hd := (diskPoint_continuous w 0 false).continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hp : ∀ᶠ z : ℂ in 𝓝 0, diskPoint w 0 false z ∉ cuts (translates X a) L :=
    hd ((cuts_closed _ _ hL sa).isOpen_compl.mem_nhds
      (show diskPoint w 0 false 0 ∉ cuts (translates X a) L by rw [diskPoint_zero,hw]; exact hx))
  have hc : ∀ᶠ z : ℂ in 𝓝 0, nearCenter L w 0 false z := by
    simpa only [pow_one] using near_radius hL w 0 false (one_ne_zero : (1:ℕ) ≠ 0)
  obtain ⟨R,hR,hs,hz⟩ := small_radius (hc.and hp)
  have hnorm (z : Disc R) : ‖z.val‖ ≤ R := by
    simpa only [mem_closedBall,dist_zero_right] using z.property
  let v := fun z : Disc R => diskPoint w 0 false z.val
  have hv : Continuous v := (diskPoint_continuous w 0 false).comp_continuous
    continuous_subtype_val (fun z => by
      simpa only [mem_ball,dist_zero_right] using (hnorm z).trans_lt hs)
  let f : C(Disc R,Sheet X a L) :=
    ⟨fun z => canonicalLift _ L (v z),canonical_lift_continuous hL hv
      (fun z => (hz _ (hnorm z)).2)⟩
  have hfx : f (origin hR) = x := by
    change canonicalLift _ L (diskPoint w 0 false 0) = x
    rw [diskPoint_zero,hw]
    exact canonical_lift_of_away hL x hx
  have hi : Function.Injective (proj.comp f) := by
    intro y z e
    have k : f y = f z := down_near (w := path w 0) hX
      (hz _ (hnorm y)).1.2 (hz _ (hnorm z)).1.2 (he _ _ e)
    exact Subtype.ext (diskPoint_inj w 0 false
      (by simpa only [mem_ball,dist_zero_right] using (hnorm y).trans_lt hs)
      (by simpa only [mem_ball,dist_zero_right] using (hnorm z).trans_lt hs)
      (congrArg (fun t : Sheet X a L => t.val.1) k))
  have ho : range (proj.comp f) ∈ 𝓝 (proj x) := by
    apply hn
    let ψ := fun y : Sheet X a L => diskCoord w 0 false y.val.1
    have hψ : Continuous ψ := (diskMap w 0 false).continuousOn_invFun.comp_continuous
      (continuous_fst.comp continuous_subtype_val) (fun _ => mem_univ _)
    have hψx : ψ x = 0 := by
      change diskCoord w 0 false x.val.1 = 0
      rw [← hw,← diskPoint_zero _ _ false,diskCoord_point _ _ _ (by simp)]
    have hmem : ∀ᶠ y in 𝓝 x, ‖ψ y‖ < R :=
      hψ.norm.continuousAt.eventually (gt_mem_nhds (by change ‖ψ x‖ < R; rwa [hψx,norm_zero]))
    filter_upwards [hmem] with y hy
    let z : Disc R := ⟨ψ y,by rw [mem_closedBall,dist_zero_right]; exact hy.le⟩
    have hy' : diskPoint w 0 false (ψ y) = y.val.1 := diskPoint_coord _ _ _ _
    have hya := (hz _ hy.le).2
    rw [hy'] at hya
    refine ⟨z,congrArg proj ?_⟩
    change canonicalLift _ L (diskPoint w 0 false (ψ y)) = y
    rw [hy']
    exact canonical_lift_of_away hL y hya
  have heq : proj.comp f (origin hR) = proj x := congrArg proj hfx
  rw [← heq] at ho
  obtain ⟨e,r,hr,hrR,het,hes,hsrc,h0⟩ := chart_of_disc hR _ hi ho
  rw [heq] at hsrc h0
  refine ⟨e,r,w,hr,hrR.trans hs,het,hsrc,h0,?_,fun z h => hz z (h.trans hrR.le)⟩
  let j := fun z : ball (0:ℂ) r =>
    (⟨z.val,ball_subset_closedBall (ball_subset_ball hrR.le z.property)⟩ : Disc R)
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  exact ⟨⟨f ∘ j,f.continuous.comp hj⟩,fun z =>
    (hes (j z) (by simpa only [mem_ball,dist_zero_right] using z.property)).symm,
    fun z => by rw [pow_one]; rfl⟩

end EveryGenus37.Banks
