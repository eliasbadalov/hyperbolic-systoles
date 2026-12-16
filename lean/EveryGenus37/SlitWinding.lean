import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith

/-!
The boundary is the doubled interval, parameterized by ℝ/Lℤ.
The real lift of a path in this circle keeps the full winding. If both
banks have the same nonexpanding real coordinate up to sign, every real
lift costs at most the projected variation. There is no finiteness
hypothesis on bank switches or subdivision of the path.
-/

open Filter Set
open scoped unitInterval Topology ENNReal

namespace EveryGenus37.Slit

variable {E : Type*} [PseudoMetricSpace E]

/-- An infinitesimal comparison with one endpoint fixed suffices. At
the supremum of the set of reachable times use the comparison backwards
first, then forwards. -/
theorem end_cost {w : I → ℝ} {z : I → E}
    (h : ∀ t, ∀ᶠ u in 𝓝 t, dist (w u) (w t) ≤ dist (z u) (z t)) :
    edist (w 0) (w 1) ≤ eVariationOn z univ := by
  let S := {u : I | edist (w 0) (w u) ≤ eVariationOn z (Icc 0 u)}
  have h0 : (0 : I) ∈ S := by simp [S]
  have step {s t : I} (hs : s ∈ S) (hst : s ≤ t)
      (ht : dist (w s) (w t) ≤ dist (z s) (z t)) : t ∈ S := by
    have hst' : edist (w s) (w t) ≤ edist (z s) (z t) := by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal ht
    have cost := hst'.trans (eVariationOn.edist_le z (left_mem_Icc.mpr hst)
      (right_mem_Icc.mpr hst))
    have hu := eVariationOn.add_le_union z (s := Icc 0 s) (t := Icc s t)
      (fun _ ha _ hb => ha.2.trans hb.1)
    rw [Icc_union_Icc_eq_Icc (show (0 : I) ≤ s from bot_le) hst] at hu
    exact (edist_triangle _ _ _).trans ((add_le_add hs cost).trans hu)
  let a := sSup S
  have ha : a ∈ S := by
    have hcl : a ∈ closure S := sSup_mem_closure ⟨0, h0⟩
    obtain ⟨v, hv, hs⟩ := mem_closure_iff_nhds.mp hcl _ (h a)
    exact step hs (le_sSup hs) hv
  have heq : a = 1 := by
    by_contra hn
    have hlt := (show a ≤ (1 : I) from le_top).lt_of_ne hn
    have hcl : a ∈ closure (Ioi a) := by
      rw [closure_Ioi' (show (Ioi a).Nonempty from ⟨1, hlt⟩)]
      exact self_mem_Ici
    obtain ⟨v, hv, hs⟩ := mem_closure_iff_nhds.mp hcl _ (h a)
    have hs' : a < v := hs
    have h' : v ∈ S := step ha hs'.le (by rw [dist_comm, dist_comm (z a)]; exact hv)
    exact hs'.not_ge (le_sSup h')
  rw [heq] at ha
  exact le_trans ha (eVariationOn.mono z (subset_univ _))

variable {L : ℝ}

/-- At a fixed time, a nearby point of the period lattice must agree
with the value at that time. This applies also if the fixed time maps
outside the period lattice. -/
private theorem fixed_period (hL : 0 < L) {f : I → ℝ} (hf : Continuous f) (t : I) :
    ∀ᶠ u in 𝓝 t, (f u : AddCircle L) = 0 → f u = f t := by
  by_cases h : (f t : AddCircle L) = 0
  · have hlim : ∀ᶠ u in 𝓝 t, dist (f u) (f t) < L / 2 :=
      hf.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hL))
    filter_upwards [hlim] with u hu
    intro hx
    have hzero : ((f u - f t : ℝ) : AddCircle L) = 0 := by rw [AddCircle.coe_sub, hx, h, sub_zero]
    have he := (AddCircle.norm_coe_eq_abs_iff L hL.ne' (x := f u - f t)).mpr
      (by rw [abs_of_pos hL, ← Real.dist_eq]; exact hu.le)
    rw [hzero, norm_zero] at he
    exact sub_eq_zero.mp (abs_eq_zero.mp he.symm)
  · have hc : Continuous (fun u => (f u : AddCircle L)) :=
      (AddCircle.isCoveringMap_coe L).continuous.comp hf
    filter_upwards [hc.continuousAt.eventually_ne h] with u hu using fun hx => (hu hx).elim

/-- Both banks have the same coordinate up to sign. Near a point with
either sign, use local discreteness for each of the two period lattices.
At a tip both comparisons are valid. -/
theorem winding_cost (hL : 0 < L) {w f : I → ℝ} {z : I → E}
    (hw : Continuous w) (hf : Continuous f)
    (hsign : ∀ t, (w t : AddCircle L) = (f t : AddCircle L) ∨
                   (w t : AddCircle L) = -(f t : AddCircle L))
    (hshort : ∀ u t, dist (f u) (f t) ≤ dist (z u) (z t)) :
    edist (w 0) (w 1) ≤ eVariationOn z univ := by
  refine end_cost (fun t => ?_)
  filter_upwards [fixed_period hL (hw.sub hf) t, fixed_period hL (hw.add hf) t] with u hp hn
  refine le_trans ?_ (hshort u t)
  rw [Real.dist_eq, Real.dist_eq]
  rcases hsign u with h | h
  · have he : w u - f u = w t - f t :=
      hp (by change ((w u - f u : ℝ) : AddCircle L) = 0; rw [AddCircle.coe_sub, h, sub_self])
    exact le_of_eq (congrArg abs (show w u - w t = f u - f t by linarith))
  · have he : w u + f u = w t + f t :=
      hn (by change ((w u + f u : ℝ) : AddCircle L) = 0; rw [AddCircle.coe_add, h, neg_add_cancel])
    rw [show w u - w t = -(f u - f t) by linarith, abs_neg]

theorem lift_with_cost (hL : 0 < L) {q : I → AddCircle L} {f : I → ℝ} {z : I → E}
    (hq : Continuous q) (hf : Continuous f)
    (hsign : ∀ t, q t = (f t : AddCircle L) ∨ q t = -(f t : AddCircle L))
    (hshort : ∀ u t, dist (f u) (f t) ≤ dist (z u) (z t))
    {w₀ : ℝ} (h₀ : q 0 = (w₀ : AddCircle L)) :
    ∃ w : I → ℝ, Continuous w ∧ w 0 = w₀ ∧ (∀ t, (w t : AddCircle L) = q t) ∧
      edist (w 0) (w 1) ≤ eVariationOn z univ := by
  obtain ⟨w, hw, hw₀⟩ := (AddCircle.isCoveringMap_coe L).exists_path_lifts ⟨q, hq⟩ w₀ h₀
  have he (t : I) : (w t : AddCircle L) = q t := congrFun hw t
  exact ⟨w, w.continuous, hw₀, he, winding_cost hL w.continuous hf
    (fun t => by rw [he]; exact hsign t) hshort⟩

end EveryGenus37.Slit

