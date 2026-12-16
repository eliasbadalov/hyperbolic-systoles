import EveryGenus37.SpinBanks
import EveryGenus37.BanksGeometry

/-! The two possible signs of a seam parameter can coincide only at an
endpoint. Such a point is covered just by its own tip chart. -/
open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks.Patch
open Slit Conformal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    {P Q R : Patch (Sewn hL ha hb)} {z v : ℂ}


theorem tip_of_fixed (hL : 0 < L) {u : AddCircle L} (he : u = -u) :
    ∃ d, u = (tip L d : AddCircle L) := by
  rcases slit_cases hL u with h|⟨d,t,ht,rfl⟩
  · exact h
  exact (signed_ne hL ht d (he.trans (signed_neg d t).symm)).elim

def ray (P : Patch (Sewn hL ha hb)) (z : ℂ) :=
  if P.m = 2 ∧ z.re < 0 then !P.d else P.d

theorem axis_read {i : ι} (hp : P.Across i) (hz : z ∈ P.e.target) (hi : z.im = 0) :
    P.point 1 z = path 1 (axisTime P.t P.d (z^P.m)) := by
  have hs := hp.2.2.2.2.1 z (P.mem.mp hz).le
  apply axis_eq hs.1
  rcases P.order with h|h
  · simp [h,hi]
  · simp [h,sq,Complex.mul_im,hi]

theorem Sides.ray_eq (D : P.Sides) (E : Q.Sides)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (h : P.Meets Q z v)
    (hl : P.e.symm z ∈ range (fromLeft hL ha hb))
    (hr : P.e.symm z ∈ range (fromRight hL ha hb))
    (hn : P.e.symm z ∉ range (Centers hL ha hb)) :
    z.im = 0 ∧ v.im = 0 ∧ P.ray z = Q.ray v := by
  have hl' : Q.e.symm v ∈ range (fromLeft hL ha hb) := h.2.2 ▸ hl
  have hr' : Q.e.symm v ∈ range (fromRight hL ha hb) := h.2.2 ▸ hr
  obtain ⟨i,hp,_,_⟩ := D.both ⟨_,h.1,hl⟩ ⟨_,h.1,hr⟩
  obtain ⟨j,hq,_,_⟩ := E.both ⟨_,h.2.1,hl'⟩ ⟨_,h.2.1,hr'⟩
  have hz := hp.real sa sb h.1 hl hr
  have hv := hq.real sa sb h.2.1 hl' hr'
  refine ⟨hz,hv,?_⟩
  have e := (hp.link hq sa sb h).2.2
  rw [axis_read hp h.1 hz,axis_read hq h.2.1 hv] at e
  have et : axisTime Q.t Q.d (v^Q.m) = axisTime P.t P.d (z^P.m) := by
    apply dist_eq_zero.mp
    rw [← path_isometry 1,e,dist_self]
  have h1 := hp.2.2.2.2.2.2 z h.1 hz
  have h2 := hq.2.2.2.2.2.2 v h.2.1 hv
  rw [et] at h2
  let t := axisTime P.t P.d (z^P.m)
  have he : signed L (P.ray z) t = signed L (Q.ray v) t :=
    (seam_injective hL ha hb (h1.symm.trans (h.2.2.trans h2))).2
  by_contra hne
  have hh : Q.ray v = !(P.ray z) := Bool.eq_not_of_ne (Ne.symm hne)
  rw [hh,signed_neg] at he
  obtain ⟨d,hd⟩ := tip_of_fixed hL he
  exact hn ⟨(i,d),(congrArg (seam hL ha hb i) hd.symm).trans h1.symm⟩

variable {κ : Type} {C : Charts (Sewn hL ha hb) κ} {i j : κ} {x : Sewn hL ha hb}

theorem regular_overlap (h : i ≠ j) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) : C.order i = 1 ∨ C.chart i x ≠ 0 := by
  rcases C.orders i with h1 | h2
  · exact Or.inl h1
  have hm : C.chart i x ∈ ((C.chart i).symm.trans (C.chart j)).source :=
    ⟨(C.chart i).map_source hi,by
      change (C.chart i).symm (C.chart i x) ∈ (C.chart j).source
      rwa [(C.chart i).left_inv hi]⟩
  have hn := C.away _ _ h _ hm h2
  exact Or.inr (norm_pos_iff.mp ((half_pos (C.small i).1).trans hn))

theorem Realized.off_center (hr : Realized C) (h : i ≠ j) (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) : x ∉ range (Centers hL ha hb) := by
  rintro ⟨k,rfl⟩
  obtain ⟨l,hl,hm,he⟩ := hr.2 k
  have H (m : κ) (hs : Centers hL ha hb k ∈ (C.chart m).source) : l = m := by
    by_contra hn
    exact ((regular_overlap hn hm hs).resolve_left (by rw [hl]; decide)) he
  exact h ((H i hi).symm.trans (H j hj))

end EveryGenus37.Banks.Patch
