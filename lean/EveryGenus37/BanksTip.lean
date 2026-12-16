import EveryGenus37.BanksDouble
import EveryGenus37.BanksLift

/-! The four sectors at each endpoint give an embedded disk. Its two
closed half disks develop via the same square in the two chosen lifts. -/

open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L R : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}

theorem near_radius (hL : 0 < L) (w : Frames) (t : ℝ) (d : Bool) {m : ℕ} (hm : m ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝 0, nearCenter L w t d (z ^ m) := by
  have h : ContinuousAt (fun z : ℂ => z ^ m) 0 := (continuous_id.pow m).continuousAt
  have hc : ContinuousAt (fun z : ℂ => diskPoint w t d (z ^ m)) 0 :=
    ((diskPoint_continuous w t d).continuousAt (isOpen_ball.mem_nhds
      (by simp [zero_pow hm] : (0:ℂ) ^ m ∈ ball (0:ℂ) 1))).comp (f := fun z : ℂ => z ^ m) h
  refine (h.norm.eventually (gt_mem_nhds (by simp [zero_pow hm] : ‖(0:ℂ)^m‖ < 1))).and ?_
  have hh : ContinuousAt (fun z : ℂ => dist (diskPoint w t d (z ^ m)) (path w t)) 0 :=
    hc.dist continuousAt_const
  exact hh.eventually (gt_mem_nhds (show dist (diskPoint w t d ((0:ℂ) ^ m))
    (path w t) < L/16 by rw [zero_pow hm,diskPoint_zero,dist_self]; positivity))

theorem small_radius {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ R → P z := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hε zero_lt_one)
  refine ⟨R,hR,hR'.trans_le (min_le_right _ _),fun z hz => he ?_⟩
  rw [mem_ball,dist_zero_right]
  exact hz.trans_lt (hR'.trans_le (min_le_left _ _))

abbrev normHalf {u : Bool} (z : halfDisc R u) : ℂ := turn (!u) (halfPt z)

theorem normHalf_im {u : Bool} (z : halfDisc R u) : 0 ≤ (normHalf z).im := by
  cases u
  · change 0 ≤ (-halfPt z).im
    rw [Complex.neg_im]
    exact neg_nonneg.mpr z.property
  · exact z.property

theorem normHalf_le {u : Bool} (z : halfDisc R u) : ‖normHalf z‖ ≤ R := by
  rw [normHalf,norm_turn]
  exact halfPt_norm z

theorem normHalf_sq {u : Bool} (z : halfDisc R u) : normHalf z ^ 2 = halfPt z ^ 2 := by
  cases u
  · exact neg_sq _
  · rfl

theorem normHalf_inj {u : Bool} {x y : halfDisc R u} (h : normHalf x = normHalf y) : x = y := by
  apply halfPt_ext
  exact (Function.LeftInverse.injective (turn_turn (!u))) h

theorem normHalf_surj (u : Bool) {z : ℂ} (hz : ‖z‖ ≤ R) (hi : 0 ≤ z.im) :
    ∃ w : halfDisc R u, normHalf w = z := by
  have hr : turn (!u) z ∈ closedBall (0:ℂ) R := by
    rwa [mem_closedBall,dist_zero_right,norm_turn]
  refine ⟨⟨⟨_,hr⟩,?_⟩,turn_turn (!u) z⟩
  cases u
  · change (-z).im ≤ 0
    rw [Complex.neg_im]
    exact neg_nonpos.mpr hi
  · exact hi

theorem tip_half [DecidableEq ι] {W : ι → Frames} (hL : 0 < L) (hd : DisjointCuts W L)
    (sep : Spaced W L) (i : ι) (d u : Bool) (hR : 0 < R) (hs : R < 1)
    (hc : ∀ z : ℂ, ‖z‖ ≤ R → nearCenter L (W i) (tip L d) d (z ^ 2)) :
    ∃ f : C(halfDisc R u, Many W L), (∀ z, TipPoint hL hd i d (normHalf z) (f z)) ∧
      range f ∈ 𝓝 (boundaryMany hL hd i (tip L d : AddCircle L)) := by
  let j : C(halfDisc R u,ℂ) :=
    ⟨normHalf,(turn_continuous (!u)).comp halfPt_cont⟩
  obtain ⟨f,hf⟩ := lift_tip hL hd sep i d j (fun z => (normHalf_le z).trans_lt hs)
    normHalf_im (fun z => hc _ (normHalf_le z))
  refine ⟨f,hf,tip_lift_nhds hL hd i d hR hc ?_⟩
  intro z hz hi x hx
  obtain ⟨w,rfl⟩ := normHalf_surj u hz hi
  exact ⟨w,TipPoint.ext sep (hc _ hz) (hf w) hx⟩

theorem tip_half_inj (hX : L ≤ sys X) (i : ι) (d u : Bool)
    (hc : ∀ z : ℂ, ‖z‖ ≤ R → nearCenter L (translates X a (i,1)) (tip L d) d (z ^ 2))
    {f : C(halfDisc R u, Sheet X a L)}
    (hf : ∀ z, TipPoint hL ha (i,1) d (normHalf z) (f z)) :
    Function.Injective (fun z => down X a L (f z)) := by
  intro x y he
  have hx := hc _ (normHalf_le x)
  have hy := hc _ (normHalf_le y)
  have h : f x = f y := down_near hX
    (by rw [(hf x).1]; exact hx.2) (by rw [(hf y).1]; exact hy.2) he
  exact normHalf_inj (TipPoint.injective hx hy (normHalf_im x) (normHalf_im y) (hf x)
    (h.symm ▸ hf y))

theorem tip_chart [Finite ι] (hL : 0 < L) (ha : DisjointCuts (translates X a) L)
    (hb : DisjointCuts (translates Y b) L)
    (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (i : ι) (d : Bool) :
    ∃ (e : OpenPartialHomeomorph (Sewn hL ha hb) ℂ) (r : ℝ), 0 < r ∧ r < 1 ∧
      e.target = ball 0 r ∧ seam hL ha hb i (tip L d : AddCircle L) ∈ e.source ∧
      e (seam hL ha hb i (tip L d : AddCircle L)) = 0 ∧
      Develops (fromLeft hL ha hb) e (semi r true) (a i) (tip L d) d 2 ∧
      Develops (fromRight hL ha hb) e (semi r false) (b i) (tip L d) d 2 ∧
      (∀ z ∈ e.target, z.im = 0 → e.symm z = seam hL ha hb i (tipAngle L d z)) ∧
      ∀ z : ℂ, ‖z‖ ≤ r → nearCenter L (a i) (tip L d) d (z ^ 2) ∧
        nearCenter L (b i) (tip L d) d (z ^ 2) := by
  let A := translates X a (i,1)
  let B := translates Y b (i,1)
  have ea : A = a i := by simp [A,translates]
  have eb : B = b i := by simp [B,translates]
  obtain ⟨R,hR,hs,hc⟩ := small_radius ((near_radius hL A (tip L d) d two_ne_zero).and
    (near_radius hL B (tip L d) d two_ne_zero))
  have hA (z : ℂ) (h : ‖z‖ ≤ R) := (hc z h).1
  have hB (z : ℂ) (h : ‖z‖ ≤ R) := (hc z h).2
  obtain ⟨f,hf,hf'⟩ := tip_half hL ha sa (i,1) d true hR hs hA
  obtain ⟨g,hg,hg'⟩ := tip_half hL hb sb (i,1) d false hR hs hB
  have hfg (x : halfDisc R true) (y : halfDisc R false) :
      fromLeft hL ha hb (f x) = fromRight hL ha hb (g y) ↔ halfPt x = halfPt y := by
    constructor
    · intro h
      obtain ⟨j,u,γ,δ,hx,hy⟩ := (opposite_eq hL ha hb _ _).mp h
      obtain ⟨hxi,_,hxu⟩ := TipPoint.on_bank sa (hA _ (normHalf_le x)) (hf x) hx
      obtain ⟨hyi,_,hyu⟩ := TipPoint.on_bank sb (hB _ (normHalf_le y)) (hg y) hy
      change (-halfPt y).im = 0 at hyi
      rw [Complex.neg_im,neg_eq_zero] at hyi
      change tipAngle L d (-halfPt y) = -u at hyu
      rw [tipAngle_neg L d _ hyi] at hyu
      exact tipAngle_injective hL (hA _ (halfPt_norm x)) (hB _ (halfPt_norm y)) hxi hyi
        (hxu.trans (neg_injective hyu).symm)
    · intro h
      have h0 : (halfPt x).im = 0 :=
        le_antisymm (by rw [h]; exact y.property) x.property
      have hy : (-halfPt y).im = 0 := by rw [← h,Complex.neg_im,h0,neg_zero]
      rw [(hf x).2 h0,(hg y).2 hy]
      change fromLeft hL ha hb (boundaryMany hL ha (i,1) (tipAngle L d (halfPt x))) =
        fromRight hL ha hb (boundaryMany hL hb (i,1) (tipAngle L d (-halfPt y)))
      rw [← h,tipAngle_neg L d _ h0,left_bank,right_bank]
  have hf0 := (hf ⟨origin hR,show (0:ℝ) ≤ 0 from le_rfl⟩).2 rfl
  change f _ = boundaryMany hL ha (i,1) (tipAngle L d 0) at hf0
  rw [tipAngle_zero] at hf0
  rw [tip_coincidence L d] at hg'
  obtain ⟨e,r,hr,hrR,het,hsrc,h0,he,he',heax⟩ :=
    double_chart (t := tip L d) (d := d) (m := 2) i (tip L d : AddCircle L) hR f g
      (fun z => by rw [← ea]; exact (hf z).1)
      (fun z => by rw [← eb,← normHalf_sq]; exact (hg z).1)
      (tipAngle L d) (fun z => (hf z).2) hf0 hf' hg' (fun _ _ h => tip_half_inj hX i d true hA hf ((sewing hL ha hb).inclL_injective h))
      (fun _ _ h => tip_half_inj hY i d false hB hg ((sewing hL ha hb).inclR_injective h)) hfg
  exact ⟨e,r,hr,hrR.trans hs,het,hsrc,h0,he,he',heax,fun z hz => by
    rw [← ea,← eb]
    exact hc z (hz.trans hrR.le)⟩

end EveryGenus37.Banks
