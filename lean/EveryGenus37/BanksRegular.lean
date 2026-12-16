import EveryGenus37.BanksTip

/-! Regular seam charts. The two choices of center on an open slit
select opposite halves of the ordinary hyperbolic disk. -/

open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L R t : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    {w : Frames} {d : Bool} {z : ℂ} {W : ι → Frames}

def nearInside (L : ℝ) (w : Frames) (t : ℝ) (d : Bool) (z : ℂ) : Prop :=
  nearCenter L w t d z ∧ (z.im = 0 → axisTime t d z ∈ Icc 0 (L/2))

theorem near_inside (hL : 0 < L) (w : Frames) (ht : t ∈ Ioo 0 (L/2)) (d : Bool) :
    ∀ᶠ z : ℂ in 𝓝 0, nearInside L w t d z := by
  let ε := min t (L/2 - t)
  have he : 0 < ε := lt_min ht.1 (sub_pos.mpr ht.2)
  have h := near_radius (L := 16 * ε) (by positivity) w t d (one_ne_zero : (1:ℕ) ≠ 0)
  filter_upwards [near_radius hL w t d (one_ne_zero : (1:ℕ) ≠ 0),h] with z hz hz'
  rw [pow_one] at hz hz'
  refine ⟨hz,fun hi => ?_⟩
  have hh := abs_lt.mp (axis_bound hz' hi)
  constructor <;> linarith [show ε ≤ t from min_le_left _ _, show ε ≤ L/2 - t from min_le_right _ _]

theorem signed_ne (hL : 0 < L) (ht : t ∈ Ioo 0 (L/2)) (c : Bool) :
    signed L c t ≠ signed L (!c) t := by
  let : Fact (0 < L) := ⟨hL⟩
  have h : (t : AddCircle L) ≠ -(t : AddCircle L) := by
    rw [Ne,eq_neg_iff_add_eq_zero,← AddCircle.coe_add,
      AddCircle.coe_eq_zero_iff_of_mem_Ico (show t+t ∈ Ico 0 L from
        ⟨by linarith [ht.1],by linarith [ht.2]⟩)]
    linarith [ht.1]
  cases c
  · exact h.symm
  · exact h

def choiceSide (d u : Bool) := if u then d else !d

theorem side_disk (u : Bool) (hz : ‖z‖ < 1) :
    side (choiceSide d u) w (diskPoint w t d z) ↔ if u then 0 ≤ z.im else z.im ≤ 0 := by
  have h1 (hi : if u then 0 ≤ z.im else z.im ≤ 0) :
      side (choiceSide d u) w (diskPoint w t d z) := by
    cases u <;> cases d
    · exact diskPoint_nonneg w t false hz hi
    · exact diskPoint_nonpos w t true hz (by
        change 0 ≤ (-z).im
        rw [Complex.neg_im]
        exact neg_nonneg.mpr hi)
    · exact diskPoint_nonpos w t false hz hi
    · exact diskPoint_nonneg w t true hz (by
        change (-z).im ≤ 0
        rw [Complex.neg_im]
        exact neg_nonpos.mpr hi)
  refine ⟨?_,h1⟩
  intro h
  by_contra hv
  have h2 : side (!(choiceSide d u)) w (diskPoint w t d z) := by
    cases u <;> cases d
    · exact diskPoint_nonpos w t false hz (le_of_not_ge hv)
    · exact diskPoint_nonneg w t true hz (by
        change (-z).im ≤ 0
        rw [Complex.neg_im]
        exact neg_nonpos.mpr (le_of_not_ge hv))
    · exact diskPoint_nonneg w t false hz (le_of_not_ge hv)
    · exact diskPoint_nonpos w t true hz (by
        change 0 ≤ (-z).im
        rw [Complex.neg_im]
        exact neg_nonneg.mpr (le_of_not_ge hv))
  have h0 : (w⁻¹ • diskPoint w t d z).re = 0 := by
    cases e : choiceSide d u <;> rw [e] at h h2
    · exact le_antisymm h h2
    · exact le_antisymm h2 h
  exact hv (by simp [(diskPoint_re_zero w t d hz).mp h0])

theorem chosen_near [DecidableEq ι] (hL : 0 < L) (hd : DisjointCuts W L) (i : ι) (c : Bool)
    (ht : t ∈ Ioo 0 (L/2)) :
    ∀ᶠ x : Many W L in 𝓝 (boundaryMany hL hd i (signed L c t)),
      side c (W i) x.val.1 ∧ x.val.2 i = signed L c (param (W i) L x.val.1) := by
  let : Fact (0 < L) := ⟨hL⟩
  have hc : Continuous (fun x : Many W L => x.val.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have hs : Continuous (fun x : Many W L => signed L (!c) (param (W i) L x.val.1)) := by
    have hh := (wrap L).continuous.comp
      ((param_continuous (W i) L).comp (continuous_fst.comp
        (show Continuous (fun x : Many W L => x.val) from continuous_subtype_val)))
    cases c
    · exact hh
    · exact hh.neg
  have ht' := Ioo_subset_Icc_self ht
  have hne : ∀ᶠ x : Many W L in 𝓝 (boundaryMany hL hd i (signed L c t)),
      x.val.2 i ≠ signed L (!c) (param (W i) L x.val.1) := by
    apply (isOpen_ne_fun hc hs).mem_nhds
    change (boundaryMany hL hd i (signed L c t)).val.2 i ≠
      signed L (!c) (param (W i) L (path (W i) ‖signed L c t‖))
    rw [boundary_coord,signed_norm hL c ht',param_on_line _ hL,min_eq_right ht'.2,max_eq_right ht'.1]
    exact signed_ne hL ht c
  filter_upwards [hne] with x hx
  cases c
  · exact (Or.resolve_left (x.property i) (fun h => hx h.2))
  · exact (Or.resolve_right (x.property i) (fun h => hx h.2))

theorem inside_half [DecidableEq ι] (hL : 0 < L) (hd : DisjointCuts W L) (sep : Spaced W L)
    (i : ι) (ht : t ∈ Ioo 0 (L/2)) (d u : Bool) (hR : 0 < R)
    (hc : ∀ z : ℂ, ‖z‖ ≤ R → nearInside L (W i) t d z) :
    ∃ f : C(halfDisc R u, Many W L),
      (∀ z, (f z).val.1 = diskPoint (W i) t d (halfPt z)) ∧
      (∀ z, (halfPt z).im = 0 →
        f z = boundaryMany hL hd i (signed L (choiceSide d u) (axisTime t d (halfPt z)))) ∧
      range f ∈ 𝓝 (boundaryMany hL hd i (signed L (choiceSide d u) t)) := by
  let c := choiceSide d u
  let v : C(halfDisc R u,ℍ) := ⟨fun z => diskPoint (W i) t d (halfPt z),
    (diskPoint_continuous (W i) t d).comp_continuous halfPt_cont
      (fun z => by simpa only [mem_ball,dist_zero_right] using (hc _ (halfPt_norm z)).1.1)⟩
  have hp (z : halfDisc R u) : side c (W i) (v z) :=
    (side_disk u (hc _ (halfPt_norm z)).1.1).mpr z.property
  have he (z : halfDisc R u) : clear W L i (v z) :=
    clear_near sep (Ioo_subset_Icc_self ht) (hc _ (halfPt_norm z)).1.2
  let f := halfLift hL i c v hp he
  refine ⟨f,fun _ => rfl,fun z hi => halfLift_boundary hL i c v hp he hd z
    ((hc _ (halfPt_norm z)).2 hi) (axis_eq (hc _ (halfPt_norm z)).1.1 hi),?_⟩
  let ψ := fun x : Many W L => diskCoord (W i) t d x.val.1
  have hψ : Continuous ψ := (diskMap (W i) t d).continuousOn_invFun.comp_continuous
    (continuous_fst.comp continuous_subtype_val) (fun _ => mem_univ _)
  have hz : ψ (boundaryMany hL hd i (signed L c t)) = 0 := by
    change diskCoord (W i) t d (path (W i) ‖signed L c t‖) = 0
    rw [signed_norm hL c (Ioo_subset_Icc_self ht),← diskPoint_zero _ _ d,
      diskCoord_point _ _ _ (by simp)]
  have hmem : ∀ᶠ x in 𝓝 (boundaryMany hL hd i (signed L c t)), ‖ψ x‖ < R :=
    hψ.norm.continuousAt.eventually (gt_mem_nhds (by change ‖ψ (boundaryMany hL hd i (signed L c t))‖ < R; rwa [hz,norm_zero]))
  filter_upwards [hmem,chosen_near hL hd i c ht] with x hx h
  have hx' : diskPoint (W i) t d (ψ x) = x.val.1 := diskPoint_coord _ _ _ _
  have hx'' : (if u then 0 ≤ (ψ x).im else (ψ x).im ≤ 0) := by
    apply (side_disk (w := W i) (t := t) (d := d) u (hc _ hx.le).1.1).mp
    rw [hx']
    exact h.1
  let z : halfDisc R u := ⟨⟨ψ x,by rw [mem_closedBall,dist_zero_right]; exact hx.le⟩,hx''⟩
  refine ⟨z,sheet_determined hL hx' (he z) ?_⟩
  have hv : v z = x.val.1 := hx'
  unfold f
  rw [halfLift_coord,hv,h.2]

theorem regular_on_bank [DecidableEq ι] {i j : ι} {s : AddCircle L} (hL : 0 < L)
    (hd : DisjointCuts W L) (sep : Spaced W L) (ht : t ∈ Ioo 0 (L/2))
    (hc : nearCenter L (W i) t d z) {x : Many W L}
    (hx : x.val.1 = diskPoint (W i) t d z) (he : x = boundaryMany hL hd j s) :
    z.im = 0 ∧ axisTime t d z = ‖s‖ := by
  have hs : ‖s‖ ∈ Icc 0 (L/2) := ⟨norm_nonneg _,by
    simpa only [abs_of_pos hL] using AddCircle.norm_le_half_period L (x := s) hL.ne'⟩
  have hv : diskPoint (W i) t d z = path (W j) ‖s‖ :=
    hx.symm.trans (congrArg (fun x : Many W L => x.val.1) he)
  by_cases e : j = i
  · subst j
    exact (axis_eq_iff hc.1).mp hv
  · exact (clear_near sep (Ioo_subset_Icc_self ht) hc.2 j e _ hs hv).elim

theorem regular_half_inj {u : Bool} (hX : L ≤ sys X)
    (hc : ∀ z : ℂ, ‖z‖ ≤ R → nearInside L w t d z)
    {f : C(halfDisc R u, Sheet X a L)}
    (hf : ∀ z, (f z).val.1 = diskPoint w t d (halfPt z)) :
    Function.Injective (fun z => down X a L (f z)) := by
  intro x y he
  have hx := (hc _ (halfPt_norm x)).1
  have hy := (hc _ (halfPt_norm y)).1
  have hh : f x = f y := down_near (w := path w t) hX
    (by rw [hf]; exact hx.2) (by rw [hf]; exact hy.2) he
  exact halfPt_ext (diskPoint_inj w t d
    (by simpa only [mem_ball,dist_zero_right] using hx.1)
    (by simpa only [mem_ball,dist_zero_right] using hy.1)
    ((hf x).symm.trans (hh.symm ▸ hf y)))

theorem regular_chart [Finite ι] (hL : 0 < L) (ha : DisjointCuts (translates X a) L)
    (hb : DisjointCuts (translates Y b) L)
    (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (i : ι) (d : Bool) (ht : t ∈ Ioo 0 (L/2)) :
    ∃ (e : OpenPartialHomeomorph (Sewn hL ha hb) ℂ) (r : ℝ), 0 < r ∧ r < 1 ∧
      e.target = ball 0 r ∧ seam hL ha hb i (signed L d t) ∈ e.source ∧
      e (seam hL ha hb i (signed L d t)) = 0 ∧
      Develops (fromLeft hL ha hb) e (semi r true) (a i) t d 1 ∧
      Develops (fromRight hL ha hb) e (semi r false) (b i) t d 1 ∧
      (∀ z ∈ e.target, z.im = 0 → e.symm z = seam hL ha hb i (signed L d (axisTime t d z))) ∧
      ∀ z : ℂ, ‖z‖ ≤ r → nearCenter L (a i) t d (z ^ 1) ∧ nearCenter L (b i) t d (z ^ 1) := by
  let A := translates X a (i,1)
  let B := translates Y b (i,1)
  have ea : A = a i := by simp [A,translates]
  have eb : B = b i := by simp [B,translates]
  obtain ⟨R,hR,hs,hc⟩ := small_radius ((near_inside hL A ht d).and (near_inside hL B ht d))
  have hA (z : ℂ) (h : ‖z‖ ≤ R) := (hc z h).1
  have hB (z : ℂ) (h : ‖z‖ ≤ R) := (hc z h).2
  obtain ⟨f,hf,hf0,hf'⟩ := inside_half hL ha sa (i,1) ht d true hR hA
  obtain ⟨g,hg,hg0,hg'⟩ := inside_half hL hb sb (i,1) ht d false hR hB
  have hfg (x : halfDisc R true) (y : halfDisc R false) :
      fromLeft hL ha hb (f x) = fromRight hL ha hb (g y) ↔ halfPt x = halfPt y := by
    constructor
    · intro h
      obtain ⟨j,u,γ,δ,hx,hy⟩ := (opposite_eq hL ha hb _ _).mp h
      have hx' := (hA _ (halfPt_norm x)).1
      have hy' := (hB _ (halfPt_norm y)).1
      obtain ⟨hxi,hxt⟩ := regular_on_bank hL ha sa ht hx' (hf x) hx
      obtain ⟨hyi,hyt⟩ := regular_on_bank hL hb sb ht hy' (hg y) hy
      exact diskPoint_inj A t d
        (by simpa only [mem_ball,dist_zero_right] using hx'.1)
        (by simpa only [mem_ball,dist_zero_right] using hy'.1)
        (by rw [axis_eq hx'.1 hxi,axis_eq hy'.1 hyi,hxt,hyt,norm_neg])
    · intro h
      have h0 : (halfPt x).im = 0 :=
        le_antisymm (by rw [h]; exact y.property) x.property
      rw [hf0 x h0,hg0 y (by rwa [← h]),← h]
      change fromLeft hL ha hb (boundaryMany hL ha (i,1) (signed L d _)) =
        fromRight hL ha hb (boundaryMany hL hb (i,1) (signed L (!d) _))
      rw [signed_neg,left_bank,right_bank]
  have hfz := hf0 ⟨origin hR,show (0:ℝ) ≤ 0 from le_rfl⟩ rfl
  change f _ = boundaryMany hL ha (i,1) (signed L d (axisTime t d 0)) at hfz
  rw [axis_zero] at hfz
  change range g ∈ 𝓝 (boundaryMany hL hb (i,1) (signed L (!d) t)) at hg'
  rw [signed_neg] at hg'
  obtain ⟨e,r,hr,hrR,het,hsrc,h0,he,he',heax⟩ :=
    double_chart (t := t) (d := d) (m := 1) i (signed L d t) hR f g
      (fun z => by rw [← ea,pow_one]; exact hf z)
      (fun z => by rw [← eb,pow_one]; exact hg z)
      (fun z => signed L d (axisTime t d z)) hf0 hfz hf' hg' (fun _ _ h => regular_half_inj hX hA hf ((sewing hL ha hb).inclL_injective h))
      (fun _ _ h => regular_half_inj hY hB hg ((sewing hL ha hb).inclR_injective h)) hfg
  exact ⟨e,r,hr,hrR.trans hs,het,hsrc,h0,he,he',heax,fun z hz => by
    rw [← ea,← eb,pow_one]
    exact ⟨(hA z (hz.trans hrR.le)).1,(hB z (hz.trans hrR.le)).1⟩⟩

end EveryGenus37.Banks
