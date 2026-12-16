import EveryGenus37.BanksOverlap

/-! Retaining signed donor frames on overlaps. The sign of the matrix
is fixed by membership in the original free donor group. -/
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


structure Sides (P : Patch (Sewn hL ha hb)) where
  l : Frames
  r : Frames
  spec : P.Outer (fromLeft hL ha hb) l ∨ P.Outer (fromRight hL ha hb) r ∨
    ∃ i, P.Across i ∧ l = a i ∧ r = b i

theorem Good.sides (h : P.Good) : Nonempty P.Sides := by
  rcases h with ⟨w,h⟩|⟨w,h⟩|⟨i,h⟩
  · exact ⟨⟨w,1,Or.inl h⟩⟩
  · exact ⟨⟨1,w,Or.inr (Or.inl h)⟩⟩
  · exact ⟨⟨a i,b i,Or.inr (Or.inr ⟨i,h,rfl,rfl⟩)⟩⟩

theorem Outer.off_right {w : Frames} (h : P.Outer (fromLeft hL ha hb) w)
    (hz : z ∈ P.e.target) : P.e.symm z ∉ range (fromRight hL ha hb) := by
  obtain ⟨x,hx,he⟩ := h.models hz
  intro hr
  rw [← hx,← left_on_cut] at hr
  exact h.2.2.2 z (P.mem.mp hz).le (he ▸ hr)

theorem Outer.off_left {w : Frames} (h : P.Outer (fromRight hL ha hb) w)
    (hz : z ∈ P.e.target) : P.e.symm z ∉ range (fromLeft hL ha hb) := by
  obtain ⟨x,hx,he⟩ := h.models hz
  intro hr
  rw [← hx,← right_on_cut] at hr
  exact h.2.2.2 z (P.mem.mp hz).le (he ▸ hr)

theorem Sides.both (D : P.Sides)
    (hl : ∃ z ∈ P.e.target, P.e.symm z ∈ range (fromLeft hL ha hb))
    (hr : ∃ z ∈ P.e.target, P.e.symm z ∈ range (fromRight hL ha hb)) :
    ∃ i, P.Across i ∧ D.l = a i ∧ D.r = b i := by
  rcases D.spec with h|h|h
  · exact (h.off_right hr.choose_spec.1 hr.choose_spec.2).elim
  · exact (h.off_left hl.choose_spec.1 hl.choose_spec.2).elim
  exact h

theorem Sides.left (D : P.Sides) (sb : Spaced (translates Y b) L)
    (hz : z ∈ P.e.target) (hm : P.e.symm z ∈ range (fromLeft hL ha hb)) :
    P.Small L D.l ∧ P.Models (fromLeft hL ha hb) D.l z ∧ (P.m = 1 ∨ 0 ≤ z.im) := by
  rcases D.spec with h|h|⟨i,h,he,_⟩
  · exact ⟨h.2.2.1,h.models hz,Or.inl h.1⟩
  · exact (h.off_left hz hm).elim
  rw [he]
  refine ⟨h.2.2.2.2.1,h.left sb hz hm,Or.inr ?_⟩
  by_contra! hn
  have hc : P.Models (fromRight hL ha hb) (b i) z :=
    models_of_develops h.2.2.2.1 ⟨P.target ▸ hz,hn.le⟩
  exact hn.ne (hc.axis hL sb h.1 h.2.1 h.2.2.2.2.2.1 hz (fun x hx =>
    (right_on_cut hL ha hb x).mpr (hx.symm ▸ hm)))

theorem Sides.right (D : P.Sides) (sa : Spaced (translates X a) L)
    (hz : z ∈ P.e.target) (hm : P.e.symm z ∈ range (fromRight hL ha hb)) :
    P.Small L D.r ∧ P.Models (fromRight hL ha hb) D.r z ∧ (P.m = 1 ∨ z.im ≤ 0) := by
  rcases D.spec with h|h|⟨i,h,_,he⟩
  · exact (h.off_right hz hm).elim
  · exact ⟨h.2.2.1,h.models hz,Or.inl h.1⟩
  rw [he]
  refine ⟨h.2.2.2.2.2.1,h.right sa hz hm,Or.inr ?_⟩
  by_contra! hn
  have hc : P.Models (fromLeft hL ha hb) (a i) z :=
    models_of_develops h.2.2.1 ⟨P.target ▸ hz,hn.le⟩
  exact hn.ne' (hc.axis hL sa h.1 h.2.1 h.2.2.2.2.1 hz (fun x hx =>
    (left_on_cut hL ha hb x).mpr (hx.symm ▸ hm)))

theorem Across.real {i : ι} (h : P.Across i) (sa : Spaced (translates X a) L)
    (sb : Spaced (translates Y b) L)
    (hz : z ∈ P.e.target) (hl : P.e.symm z ∈ range (fromLeft hL ha hb))
    (hr : P.e.symm z ∈ range (fromRight hL ha hb)) : z.im = 0 :=
  (h.left sb hz hl).axis hL sa h.1 h.2.1 h.2.2.2.2.1 hz (fun x hx =>
    (left_on_cut hL ha hb x).mpr (hx.symm ▸ hr))

end EveryGenus37.Banks.Patch
