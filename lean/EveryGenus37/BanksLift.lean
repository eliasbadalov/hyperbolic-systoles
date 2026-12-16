import EveryGenus37.BanksChart
import EveryGenus37.BanksNear
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The closed upper half of a square-root disk develops into a cut
donor. Its real diameter traverses both open banks, and the negative
axis in the squared disk is internal to the donor. -/

open Set Metric
open scoped UpperHalfPlane Classical
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

variable {ι T : Type} [TopologicalSpace T] {L : ℝ} {W : ι → Frames}

theorem sheet_determined {i : ι} (hL : 0 < L) {x y : Many W L}
    (h : x.val.1 = y.val.1) (ha : clear W L i x.val.1) (he : x.val.2 i = y.val.2 i) :
    x = y := by
  apply Subtype.ext
  refine Prod.ext h (funext fun j => ?_)
  by_cases hi : j = i
  · exact hi.symm ▸ he
  have hy := y.property j
  rw [← h] at hy
  exact (canonical_unique hL (ha j hi) (x.property j)).symm.trans
    (canonical_unique hL (ha j hi) hy)

theorem lift_split (hL : 0 < L) (i : ι) (b : Bool) (f : C(T,ℍ)) (s : C(T,ℝ))
    (ha : ∀ t, clear W L i (f t))
    (hp : ∀ t, 0 ≤ s t → side b (W i) (f t))
    (hm : ∀ t, s t ≤ 0 → side (!b) (W i) (f t))
    (he : ∀ t, s t = 0 →
      signed L b (param (W i) L (f t)) = signed L (!b) (param (W i) L (f t))) :
    ∃ g : C(T, Many W L), (∀ t, (g t).val.1 = f t) ∧
      ∀ t, (g t).val.2 i = signed L (if 0 ≤ s t then b else !b) (param (W i) L (f t)) := by
  let S := {t | 0 ≤ s t}
  let U := {t | s t ≤ 0}
  have hS : IsClosed S := isClosed_le continuous_const s.continuous
  have hU : IsClosed U := isClosed_le s.continuous continuous_const
  have hSU : S ∪ U = univ := eq_univ_of_forall (fun t => le_total 0 (s t))
  let up := halfLift hL i b (f.restrict S) (fun t => hp t t.property) (fun t => ha t)
  let dn := halfLift hL i (!b) (f.restrict U) (fun t => hm t t.property) (fun t => ha t)
  have upc (t : S) : (up t).val.2 i = signed L b (param (W i) L (f t)) :=
    halfLift_coord hL i b (f.restrict S) (fun y => hp y y.property) (fun y => ha y) t
  have dnc (t : U) : (dn t).val.2 i = signed L (!b) (param (W i) L (f t)) :=
    halfLift_coord hL i (!b) (f.restrict U) (fun y => hm y y.property) (fun y => ha y) t
  have hover (t) (h : t ∈ S) (k : t ∈ U) : up ⟨t,h⟩ = dn ⟨t,k⟩ := by
    apply sheet_determined (x := up ⟨t,h⟩) (y := dn ⟨t,k⟩) (i := i) hL rfl (ha t)
    exact (upc ⟨t,h⟩).trans ((he t (le_antisymm k h)).trans (dnc ⟨t,k⟩).symm)
  obtain ⟨g,hg,hg'⟩ := glue_two hS hU hSU up dn hover
  refine ⟨g,fun t => ?_,fun t => ?_⟩
  · rcases le_total 0 (s t) with h|h
    · rw [show g t = up ⟨t,h⟩ from hg ⟨t,h⟩]
      rfl
    · rw [show g t = dn ⟨t,h⟩ from hg' ⟨t,h⟩]
      rfl
  · by_cases h : 0 ≤ s t
    · rw [ite_eq_left h,show g t = up ⟨t,h⟩ from hg ⟨t,h⟩]
      exact upc ⟨t,h⟩
    · have hk := le_of_not_ge h
      rw [ite_eq_right h,show g t = dn ⟨t,hk⟩ from hg' ⟨t,hk⟩]
      exact dnc ⟨t,hk⟩

variable [DecidableEq ι]

def TipPoint (hL : 0 < L) (hd : DisjointCuts W L) (i : ι) (b : Bool)
    (z : ℂ) (x : Many W L) : Prop :=
  x.val.1 = diskPoint (W i) (tip L b) b (z ^ 2) ∧
    (z.im = 0 → x = boundaryMany hL hd i (tipAngle L b z))

theorem lift_tip (hL : 0 < L) (hd : DisjointCuts W L) (sep : Spaced W L)
    (i : ι) (b : Bool) (z : C(T,ℂ))
    (hz : ∀ t, ‖z t‖ < 1) (hu : ∀ t, 0 ≤ (z t).im)
    (hc : ∀ t, nearCenter L (W i) (tip L b) b (z t ^ 2)) :
    ∃ g : C(T, Many W L), ∀ t, TipPoint hL hd i b (z t) (g t) := by
  let f : C(T,ℍ) := ⟨fun t => diskPoint (W i) (tip L b) b (z t ^ 2),
    (diskPoint_continuous (W i) (tip L b) b).comp_continuous
      (z.continuous.pow 2) (fun t => by simpa only [mem_ball,dist_zero_right] using (hc t).1)⟩
  let s : C(T,ℝ) := ⟨fun t => (z t).re,Complex.continuous_re.comp z.continuous⟩
  have ha (t) : clear W L i (f t) := clear_near sep (tip_mem hL b) (hc t).2
  have hp (t) (h : 0 ≤ s t) : side b (W i) (f t) := by
    have ho : 0 ≤ (z t).re * (z t).im := mul_nonneg h (hu t)
    cases b
    · exact diskSquare_nonpos _ _ false (hz t) ho
    · exact diskSquare_nonneg _ _ true (hz t) (neg_nonpos.mpr ho)
  have hm (t) (h : s t ≤ 0) : side (!b) (W i) (f t) := by
    have ho : (z t).re * (z t).im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (hu t)
    cases b
    · exact diskSquare_nonneg _ _ false (hz t) ho
    · exact diskSquare_nonpos _ _ true (hz t) (neg_nonneg.mpr ho)
  obtain ⟨g,hg,hg'⟩ := lift_split hL i b f s ha hp hm
    (fun t h => negative_axis (b := b) (w := W i) hL (hc t).1 h)
  refine ⟨g,fun t => ⟨hg t,fun hi => ?_⟩⟩
  have he : f t = path (W i) (axisTime (tip L b) b (z t ^ 2)) :=
    axis_eq (hc t).1 (by simp [sq,Complex.mul_im,hi])
  have ht := positive_axis hL (hc t) hi
  apply eq_boundary
  · rw [hg,he,tipAngle_norm hL (hc t) hi]
  · rw [hg',he,param_on_line _ hL,min_eq_right ht.2,max_eq_right ht.1]
    rfl

variable {hL : 0 < L} {hd : DisjointCuts W L} {i : ι} {b : Bool} {z v : ℂ}
  {x y : Many W L}

theorem TipPoint.ext (sep : Spaced W L) (h : nearCenter L (W i) (tip L b) b (z ^ 2))
    (hx : TipPoint hL hd i b z x) (hy : TipPoint hL hd i b z y) : x = y := by
  by_cases hi : z.im = 0
  · exact (hx.2 hi).trans (hy.2 hi).symm
  have hu (t : Many W L) (ht : TipPoint hL hd i b z t) : t.val.1 ∉ cuts W L := by
    rw [ht.1]
    intro he
    obtain ⟨j,s,hs,hj⟩ := mem_iUnion.mp he
    by_cases e : j = i
    · subst j
      exact hi ((square_on_slit hL h).mp ⟨s,hs,hj.symm⟩)
    exact clear_near sep (tip_mem hL b) h.2 j e s hs hj.symm
  have he := canonical_lift_of_away hL x (hu _ hx)
  rw [hx.1,← hy.1] at he
  exact he.symm.trans (canonical_lift_of_away hL y (hu _ hy))

theorem TipPoint.injective (h : nearCenter L (W i) (tip L b) b (z ^ 2))
    (k : nearCenter L (W i) (tip L b) b (v ^ 2))
    (hz : 0 ≤ z.im) (hv : 0 ≤ v.im)
    (hx : TipPoint hL hd i b z x) (hy : TipPoint hL hd i b v x) : z = v := by
  have he : z ^ 2 = v ^ 2 := diskPoint_inj _ _ _
    (by simpa only [mem_ball,dist_zero_right] using h.1)
    (by simpa only [mem_ball,dist_zero_right] using k.1) (hx.1.symm.trans hy.1)
  rcases eq_or_eq_neg_of_sq_eq_sq z v he with e|e
  · exact e
  have hn := congrArg Complex.im e
  rw [Complex.neg_im] at hn
  have hi : z.im = 0 := by linarith
  have hi' : v.im = 0 := by linarith
  have hh := boundary_injective hL hd ((hx.2 hi).symm.trans (hy.2 hi'))
  exact tipAngle_injective hL h k hi hi' hh.2

theorem TipPoint.on_bank (sep : Spaced W L)
    (h : nearCenter L (W i) (tip L b) b (z ^ 2)) (hx : TipPoint hL hd i b z x)
    {j : ι} {u : AddCircle L} (he : x = boundaryMany hL hd j u) :
    z.im = 0 ∧ i = j ∧ tipAngle L b z = u := by
  have hq : ‖u‖ ∈ Icc 0 (L/2) := ⟨norm_nonneg _, by
    simpa only [abs_of_pos hL] using AddCircle.norm_le_half_period L (x := u) hL.ne'⟩
  have hp : diskPoint (W i) (tip L b) b (z ^ 2) = path (W j) ‖u‖ :=
    hx.1.symm.trans (congrArg (fun y : Many W L => y.val.1) he)
  have he' : j = i := by
    by_contra hn
    exact clear_near sep (tip_mem hL b) h.2 j hn _ hq hp
  subst j
  have hi := (square_on_slit hL h).mp ⟨_,hq,hp⟩
  exact ⟨hi,boundary_injective hL hd ((hx.2 hi).symm.trans he)⟩

omit [DecidableEq ι] in
theorem upper_root (u : ℂ) : ∃ z : ℂ, 0 ≤ z.im ∧ z ^ 2 = u := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq u zero_lt_two
  rcases le_total 0 z.im with h|h
  · exact ⟨z,h,hz⟩
  · exact ⟨-z,by rw [Complex.neg_im]; exact neg_nonneg.mpr h,by rw [neg_sq,hz]⟩

theorem tip_point_exists (hL : 0 < L) (hd : DisjointCuts W L)
    (i : ι) (b : Bool) {R : ℝ} (hR : 0 < R)
    (hc : ∀ z : ℂ, ‖z‖ ≤ R → nearCenter L (W i) (tip L b) b (z ^ 2))
    (x : Many W L) (hx : ‖diskCoord (W i) (tip L b) b x.val.1‖ < R ^ 2) :
    ∃ z : ℂ, ‖z‖ ≤ R ∧ 0 ≤ z.im ∧ TipPoint hL hd i b z x := by
  obtain ⟨z,hz,hzz⟩ := upper_root (diskCoord (W i) (tip L b) b x.val.1)
  have hr : ‖z‖ ≤ R := by
    rw [← hzz,norm_pow] at hx
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hR.le hx.le
  have he : x.val.1 = diskPoint (W i) (tip L b) b (z ^ 2) := by
    rw [hzz,diskPoint_coord]
  by_cases hi : z.im = 0
  · have h := hc z hr
    have ht := positive_axis hL h hi
    have hp : x.val.1 = path (W i) (axisTime (tip L b) b (z ^ 2)) :=
      he.trans (axis_eq h.1 (by simp [sq,Complex.mul_im,hi]))
    have hs : x.val.2 i = tipAngle L b z ∨ x.val.2 i = -tipAngle L b z := by
      have hm := x.property i
      simp only [Cut,mem_ofPred_eq,hp,param_on_line _ hL,min_eq_right ht.2,max_eq_right ht.1] at hm
      have h' := hm.imp And.right And.right
      let s := axisTime (tip L b) b (z ^ 2)
      have hu (c : Bool) : x.val.2 i = signed L c s ∨ x.val.2 i = -signed L c s := by
        cases c
        · change x.val.2 i = -(s : AddCircle L) ∨ x.val.2 i = - -(s : AddCircle L)
          rw [neg_neg]
          exact h'.symm
        · exact h'
      exact hu _
    rcases hs with hq|hq
    · refine ⟨z,hr,hz,he,fun _ => eq_boundary hL hd _ _ _ ?_ hq⟩
      rw [tipAngle_norm hL h hi,hp]
    · refine ⟨-z,by rwa [norm_neg],by simp [hi],by rw [neg_sq,← he],fun _ => ?_⟩
      rw [tipAngle_neg L b z hi]
      exact eq_boundary hL hd _ _ _ (by rw [norm_neg,tipAngle_norm hL h hi,hp]) hq
  · exact ⟨z,hr,hz,he,fun h => (hi h).elim⟩

open scoped Topology in
theorem tip_lift_nhds (hL : 0 < L) (hd : DisjointCuts W L) (i : ι) (b : Bool)
    {R : ℝ} (hR : 0 < R)
    (hc : ∀ z : ℂ, ‖z‖ ≤ R → nearCenter L (W i) (tip L b) b (z ^ 2))
    {U : Set (Many W L)} (hu : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.im →
      ∀ x : Many W L, TipPoint hL hd i b z x → x ∈ U) :
    U ∈ 𝓝 (boundaryMany hL hd i (tip L b : AddCircle L)) := by
  let ψ := fun x : Many W L => diskCoord (W i) (tip L b) b x.val.1
  have hψ : Continuous ψ := (diskMap (W i) (tip L b) b).continuousOn_invFun.comp_continuous
    (continuous_fst.comp continuous_subtype_val) (fun _ => mem_univ _)
  have hz : ψ (boundaryMany hL hd i (tip L b : AddCircle L)) = 0 := by
    change diskCoord (W i) (tip L b) b (path (W i) ‖(tip L b : AddCircle L)‖) = 0
    have he : ‖(tip L b : AddCircle L)‖ = tip L b := signed_norm hL true (tip_mem hL b)
    rw [he,← diskPoint_zero _ _ b,diskCoord_point _ _ _ (by simp)]
  have hmem : {x | ‖ψ x‖ < R ^ 2} ∈ 𝓝 (boundaryMany hL hd i (tip L b : AddCircle L)) :=
    (isOpen_lt hψ.norm continuous_const).mem_nhds (by
      change ‖ψ _‖ < R ^ 2
      rw [hz,norm_zero]
      positivity)
  apply Filter.mem_of_superset hmem
  intro x hx
  obtain ⟨z,hr,hi,he⟩ := tip_point_exists hL hd i b hR hc x hx
  exact hu z hr hi x he

end EveryGenus37.Banks
