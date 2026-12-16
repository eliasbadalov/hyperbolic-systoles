import EveryGenus37.SlitFlow
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.LocallyFinite

/-!
Short closed curves cannot cut off any point of an omitted slit from
infinity. This argument applies to the entire image of a self-intersecting
loop, without replacing nonabelian nullhomotopy by a winding-number test.
-/

open Set Metric
open scoped unitInterval UpperHalfPlane ENNReal Topology

namespace EveryGenus37.Slit

private theorem ordered_loop {E : Type*} [PseudoMetricSpace E] (z : I → E) (hz : z 0 = z 1)
    {s t : I} (hst : s ≤ t) :
    edist (z s) (z t) + edist (z s) (z t) ≤ eVariationOn z univ := by
  have add (a b c : I) (hab : a ≤ b) (hbc : b ≤ c) :
      eVariationOn z (Icc a b) + eVariationOn z (Icc b c) = eVariationOn z (Icc a c) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc z hab hbc (mem_univ b)
  have cost (a b : I) (h : a ≤ b) : edist (z a) (z b) ≤ eVariationOn z (Icc a b) :=
    eVariationOn.edist_le z (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  have hs : (0 : I) ≤ s := bot_le
  have ht : t ≤ (1 : I) := le_top
  have h := edist_triangle (z s) (z 0) (z t)
  rw [edist_comm (z s) (z 0), hz, edist_comm (z 1) (z t), ← hz] at h
  have hlast := cost t 1 ht
  rw [← hz] at hlast
  have h' := add_le_add (h.trans (add_le_add (cost 0 s hs) hlast)) (cost s t hst)
  rw [add_right_comm, add _ _ _ hs hst, add _ _ _ (hs.trans hst) ht,
    ← unitInterval.univ_eq_Icc] at h'
  exact h'

/-- Any two points of a length-<L closed curve are strictly less than L/2 apart. -/
theorem loop_diameter {E : Type*} [PseudoMetricSpace E] (z : I → E) (hz : z 0 = z 1)
    {L : ℝ} (hlen : eVariationOn z univ < ENNReal.ofReal L) (s t : I) :
    dist (z s) (z t) < L / 2 := by
  have h : edist (z s) (z t) + edist (z s) (z t) ≤ eVariationOn z univ := by
    rcases le_total s t with hs | hs
    · exact ordered_loop z hz hs
    · rw [edist_comm]; exact ordered_loop z hz hs
  rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at h
  have h' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (add_nonneg dist_nonneg dist_nonneg)).mp (h.trans_lt hlen)
  linarith

/-- One whole supporting half-line, including the omitted slit, avoids
the curve. Otherwise the curve meets both tails and has diameter ≥ L/2. -/
theorem clear_ray {z : I → ℍ} {L : ℝ} (hz : z 0 = z 1)
    (hlen : eVariationOn z univ < ENNReal.ofReal L) (w : Frames)
    (homit : ∀ s ∈ Icc 0 (L/2), path w s ∉ range z) :
    (∀ s ≤ L/2, path w s ∉ range z) ∨ (∀ s ≥ 0, path w s ∉ range z) := by
  by_contra! h
  obtain ⟨⟨a, ha, i, hi⟩, b, hb, j, hj⟩ := h
  have ha' : a < 0 := lt_of_not_ge (fun h' => homit _ ⟨h', ha⟩ ⟨i, hi⟩)
  have hb' : L / 2 < b := lt_of_not_ge (fun h' => homit _ ⟨hb, h'⟩ ⟨j, hj⟩)
  have h' := loop_diameter z hz hlen j i
  rw [hj, hi, path_isometry, Real.dist_eq] at h'
  linarith [le_abs_self (b - a)]

def Escapes (z : I → ℍ) (x : ℍ) : Prop :=
  ∀ K : Set ℍ, IsCompact K → ∃ y ∉ K, JoinedIn (range z)ᶜ x y

theorem escapes_slit {z : I → ℍ} {L : ℝ} (hz : z 0 = z 1)
    (hlen : eVariationOn z univ < ENNReal.ofReal L) (w : Frames)
    (homit : ∀ s ∈ Icc 0 (L/2), path w s ∉ range z)
    {s : ℝ} (hs : s ∈ Icc 0 (L/2)) : Escapes z (path w s) := by
  intro K hK
  obtain ⟨R,hR,hb⟩ := hK.isBounded.subset_closedBall_lt 0 (path w 0)
  have out (u : ℝ) (hu : R < |u|) : path w u ∉ K := by
    intro h
    have h' := mem_closedBall.mp (hb h)
    rw [path_isometry, Real.dist_eq, sub_zero] at h'
    exact hu.not_ge h'
  have hc := (Isometry.of_dist_eq (path_isometry w)).continuous
  rcases clear_ray hz hlen w homit with h | h
  · have hp := ((convex_Iic (L / 2) : Convex ℝ _).isPathConnected nonempty_Iic).image hc
    have hu : -R - 1 ≤ L / 2 := by linarith [hs.1, hs.2]
    refine ⟨_, out (-R - 1) (by linarith [neg_le_abs (-R - 1)]),
      (hp.joinedIn _ ⟨s, hs.2, rfl⟩ _ ⟨_, hu, rfl⟩).mono ?_⟩
    rintro _ ⟨u, hu', rfl⟩
    exact h u hu'
  · have hp := ((convex_Ici (0 : ℝ) : Convex ℝ _).isPathConnected nonempty_Ici).image hc
    have hu : 0 ≤ R + 1 := by linarith
    refine ⟨_, out (R + 1) (by linarith [le_abs_self (R + 1)]),
      (hp.joinedIn _ ⟨s, hs.1, rfl⟩ _ ⟨_, hu, rfl⟩).mono ?_⟩
    rintro _ ⟨u, hu', rfl⟩
    exact h u hu'

variable {ι : Type*} (W : ι → Frames) (L : ℝ)

def cuts : Set ℍ := ⋃ i, path (W i) '' Icc 0 (L / 2)

theorem cuts_locally_finite (hL : 0 < L)
    (sep : ∀ i j, i ≠ j → ∀ s ∈ Icc 0 (L/2), ∀ t ∈ Icc 0 (L/2),
      L/4 ≤ dist (path (W i) s) (path (W j) t)) :
    LocallyFinite (fun i => path (W i) '' Icc 0 (L / 2)) := by
  intro x
  refine ⟨ball x (L / 8), ball_mem_nhds _ (by positivity), Set.Subsingleton.finite ?_⟩
  rintro i ⟨_, ⟨s, hs, rfl⟩, hx⟩ j ⟨_, ⟨t, ht, rfl⟩, hy⟩
  by_contra hij
  have h := sep i j hij s hs t ht
  linarith [dist_triangle_right (path (W i) s) (path (W j) t) x, mem_ball.mp hx, mem_ball.mp hy]

theorem cuts_closed (hL : 0 < L)
    (sep : ∀ i j, i ≠ j → ∀ s ∈ Icc 0 (L/2), ∀ t ∈ Icc 0 (L/2),
      L/4 ≤ dist (path (W i) s) (path (W j) t)) : IsClosed (cuts W L) :=
  (cuts_locally_finite W L hL sep).isClosed_iUnion (fun i => (isCompact_Icc.image
    (Isometry.of_dist_eq (path_isometry (W i))).continuous).isClosed)

theorem escapes_cuts {z : I → ℍ} (hz : z 0 = z 1)
    (hlen : eVariationOn z univ < ENNReal.ofReal L) (homit : ∀ u, z u ∉ cuts W L)
    (x : ℍ) (hx : x ∈ cuts W L) : Escapes z x := by
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hx
  refine escapes_slit hz hlen (W i) ?_ hs
  rintro t ht ⟨u, hu⟩
  exact homit u (mem_iUnion.mpr ⟨i,t,ht,hu.symm⟩)

end EveryGenus37.Slit

