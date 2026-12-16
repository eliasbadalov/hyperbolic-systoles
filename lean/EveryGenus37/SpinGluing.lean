import EveryGenus37.SpinRatio
import EveryGenus37.SpinRays
import EveryGenus37.SlitUnion

/-! The two signs selected by the half disks cancel in a transition
at every point of a seam in an overlap. -/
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


def chooseLeft (hL : 0 < L) (ha : DisjointCuts (translates X a) L)
    (hb : DisjointCuts (translates Y b) L) (x : Sewn hL ha hb) : Bool :=
  decide (x ∈ range (fromLeft hL ha hb))

theorem Sides.compatible (D : P.Sides)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    {x : Sewn hL ha hb} (hx : x ∈ P.e.source) :
    P.Compatible (chooseLeft hL ha hb x) (P.e x) := by
  have hz := P.e.map_source hx
  by_cases h : x ∈ range (fromLeft hL ha hb)
  · have hd : chooseLeft hL ha hb x = true := decide_eq_true h
    rw [hd]
    exact (D.left sb hz (by rwa [P.e.left_inv hx])).2.2
  have hd : chooseLeft hL ha hb x = false := decide_eq_false h
  rw [hd]
  exact (D.right sa hz (by rw [P.e.left_inv hx]; exact (sewn_cases hL ha hb x).resolve_left h)).2.2

theorem root_axis (P : Patch (Sewn hL ha hb)) {z : ℂ} (hi : z.im = 0) :
    P.root false z = turn (P.ray z) (P.root true z) := by
  have h : axisBank P.d P.m z = P.ray z := by
    rcases P.order with h|h
    · simp [axisBank,ray,h]
    · by_cases h' : z.re < 0
      · simp [axisBank,ray,h,h',not_le.mpr h']
      · simp [axisBank,ray,h,h',le_of_not_gt h']
  rw [root,root,modelRoot_axis _ _ _ _ hi,h]

theorem ratio_agrees (D : P.Sides) (E : Q.Sides) (g : Frames)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    {x : Sewn hL ha hb} (hp : x ∈ P.e.source) (hq : x ∈ Q.e.source)
    (hn : x ∉ range (Centers hL ha hb))
    (hl : x ∈ range (fromLeft hL ha hb)) (hr : x ∈ range (fromRight hL ha hb)) :
    P.ratio Q g false x = P.ratio Q g true x := by
  obtain ⟨hz,hv,he⟩ := D.ray_eq E sa sb (Meets.of_mem hp hq)
    (by rwa [P.e.left_inv hp]) (by rwa [P.e.left_inv hp]) (by rwa [P.e.left_inv hp])
  unfold ratio
  rw [P.root_axis hz,Q.root_axis hv,he]
  cases Q.ray (Q.e x) <;> simp [turn]

def twist (P Q : Patch (Sewn hL ha hb)) (g : Frames) (x : Sewn hL ha hb) :=
  P.ratio Q g (chooseLeft hL ha hb x) x

theorem twist_cont [Finite ι] (D : P.Sides) (E : Q.Sides) (g : Frames)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (hn : ∀ x ∈ P.e.source ∩ Q.e.source, x ∉ range (Centers hL ha hb))
    (hq : ∀ x ∈ P.e.source ∩ Q.e.source, Q.m = 1 ∨ Q.e x ≠ 0) :
    ContinuousOn (P.twist Q g) (P.e.source ∩ Q.e.source) := by
  have hc (d : Bool) : ContinuousOn (P.ratio Q g d) (P.e.source ∩ Q.e.source) :=
    fun x hx => (ratio_cont g d hx.1 hx.2 (hq x hx)).continuousWithinAt
  apply continuous_of_banks hL ha hb
  · apply ((hc true).mono inter_subset_left).congr
    intro x hx
    rw [twist,show chooseLeft hL ha hb x = true from decide_eq_true hx.2]
  · apply ((hc false).mono inter_subset_left).congr
    intro x hx
    by_cases hl : x ∈ range (fromLeft hL ha hb)
    · rw [twist,show chooseLeft hL ha hb x = true from decide_eq_true hl]
      exact (ratio_agrees D E g sa sb hx.1.1 hx.1.2 (hn _ hx.1) hl hx.2).symm
    rw [twist,show chooseLeft hL ha hb x = false from decide_eq_false hl]

end EveryGenus37.Banks.Patch
