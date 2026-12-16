import EveryGenus37.SpinGluing
import EveryGenus37.SpinAtlas

/-! Construction of a spin atlas on the actual sewn space. Off-diagonal
transitions avoid all branch centers, so every denominator is nonzero. -/
open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks.Patch
open Slit EveryGenus37.Conformal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    {P Q R : Patch (Sewn hL ha hb)} {z v : ℂ}


theorem Signed.self {D : P.Sides} {g : Frames} (h : Signed D D g)
    {x : Sewn hL ha hb} (hx : x ∈ P.e.source) : g = 1 := by
  have hm : P.Meets P (P.e x) (P.e x) := Meets.of_mem hx hx
  have he := h.triple h h hm hm
  exact mul_right_cancel (he.trans (one_mul _).symm)

theorem identity_deriv {Z : Type} [TopologicalSpace Z] (e : OpenPartialHomeomorph Z ℂ)
    {x : Z} (hx : x ∈ e.source) : HasDerivAt (e.symm.trans e) 1 (e x) := by
  apply (hasDerivAt_id (e x)).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz using e.right_inv hz

theorem Realized.roots [Finite ι] {κ : Type} {C : Charts (Sewn hL ha hb) κ} (hr : Realized C)
    (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L) :
    Spin.HasRoots C.chart := by
  choose F hf using hr.1
  let D (i) := (hf i).1.sides.some
  choose g hg using fun i j => signed_exists (D i) (D j) hX hY sa sb
  have he : C.chart = fun i => (F i).e := funext fun i => (hf i).2.1
  have reg {i j : κ} {x} (h : i ≠ j) (hi : x ∈ (F i).e.source) (hj : x ∈ (F j).e.source) :
      (F i).m = 1 ∨ (F i).e x ≠ 0 := by
    have hi' : x ∈ (C.chart i).source := by rwa [he]
    have hj' : x ∈ (C.chart j).source := by rwa [he]
    have hl := regular_overlap h hi' hj'
    rwa [he,(hf i).2.2.1] at hl
  let c (i j : κ) (x : Sewn hL ha hb) : ℂ :=
    if i = j then 1 else (F i).twist (F j) (g i j) x
  rw [he]
  refine ⟨c,?_,?_,?_⟩
  · intro i j
    by_cases h : i = j
    · simp only [c,ite_eq_left h]
      exact continuousOn_const
    simp only [c,ite_eq_right h]
    refine twist_cont (D i) (D j) _ sa sb ?_ (fun _ hx => reg (Ne.symm h) hx.2 hx.1)
    intro x hx
    apply hr.off_center h
    · rw [he]
      exact hx.1
    rw [he]
    exact hx.2
  · intro i j x hi hj
    by_cases h : i = j
    · subst j
      simp only [c,ite_true,one_pow]
      exact identity_deriv _ hi
    simp only [c,ite_eq_right h]
    exact ratio_deriv (hg i j).1 hi hj ((D i).compatible sa sb hi)
      ((D j).compatible sa sb hj) (reg (Ne.symm h) hj hi)
  · intro i j k x hi hj hk
    by_cases hij : i = j
    · subst j
      simp [c]
    by_cases hjk : j = k
    · subst k
      simp [c]
    have ht := (hg i j).triple (hg j k) (hg i k) (Meets.of_mem hi hj) (Meets.of_mem hj hk)
    have hm := ratio_triple (R := F k) (chooseLeft hL ha hb x) (hg i j).1 ht hi hj
      (reg (Ne.symm hij) hj hi)
    simp only [c,ite_eq_right hij,ite_eq_right hjk,twist]
    by_cases hik : i = k
    · subst k
      rw [hm,ite_eq_left rfl,(hg i i).self hi,ratio_id _ hi (reg hij hi hj)]
    rw [ite_eq_right hik]
    exact hm

end EveryGenus37.Banks.Patch
