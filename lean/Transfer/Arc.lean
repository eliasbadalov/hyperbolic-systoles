import Transfer.Length
import Mathlib.Topology.MetricSpace.Isometry

open Set
namespace Transfer

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

/-- Unit-speed restrictions of minimizing segments in the native cover. -/
structure Arc (c : ℝ → M) (a b : ℝ) : Prop where
  pos : a < b
  speed : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (c u) (c v) = |u-v|

variable {c : ℝ → M} {a b : ℝ}

theorem Arc.restrict (h : Arc c a b) {u v : ℝ} (ha : a ≤ u) (hu : u < v) (hb : v ≤ b) :
    Arc c u v :=
  ⟨hu,fun _ hx _ hy => h.speed _ (Icc_subset_Icc ha hb hx) _ (Icc_subset_Icc ha hb hy)⟩

theorem Arc.cont (h : Arc c a b) : ContinuousOn c (Icc a b) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [h.speed x hx y hy,Real.dist_eq,NNReal.coe_one,one_mul,le_refl]

theorem Arc.between (h : Arc c a b) {u v : ℝ} (ha : a ≤ u) (hu : u ≤ v) (hb : v ≤ b) :
    dist (c u) (c v) = v - u := by
  rw [h.speed u ⟨ha,hu.trans hb⟩ v ⟨ha.trans hu,hb⟩,abs_of_nonpos (sub_nonpos.mpr hu),neg_sub]

/-- Select a maximal seam-free interval by compactness. Accumulation of
contacts at the endpoints is allowed. -/
theorem Arc.interval (h : Arc c a b) {S : Set M} (hc : IsClosed S)
    (ha : c a ∈ S) (hb : c b ∈ S) (hout : ¬ MapsTo c (Icc a b) S) :
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ c u ∈ S ∧ c v ∈ S ∧ MapsTo c (Ioo u v) Sᶜ := by
  change ¬ ∀ t ∈ Icc a b, c t ∈ S at hout
  push Not at hout
  obtain ⟨t,⟨hat,htb⟩,ht⟩ := hout
  have compact {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) :
      IsCompact (Icc u v ∩ c ⁻¹' S) :=
    isCompact_Icc.of_isClosed_subset
      ((h.cont.mono (Icc_subset_Icc hu hv)).preimage_isClosed_of_isClosed isClosed_Icc hc)
      inter_subset_left
  obtain ⟨u,hu,hmax⟩ := (compact le_rfl htb).exists_isMaxOn
    ⟨a,⟨le_rfl,hat⟩,ha⟩ continuous_id.continuousOn
  obtain ⟨v,hv,hmin⟩ := (compact hat le_rfl).exists_isMinOn
    ⟨b,⟨htb,le_rfl⟩,hb⟩ continuous_id.continuousOn
  have hut : u < t := lt_of_le_of_ne hu.1.2 (fun e => ht (e ▸ hu.2))
  have htv : t < v := lt_of_le_of_ne hv.1.1 (fun e => ht (e.symm ▸ hv.2))
  refine ⟨u,v,hu.1.1,hut.trans htv,hv.1.2,hu.2,hv.2,?_⟩
  intro x hx hx'
  rcases le_total x t with hxt | htx
  · exact hx.1.not_ge (hmax ⟨⟨hu.1.1.trans hx.1.le,hxt⟩,hx'⟩)
  · exact hx.2.not_ge (hmin ⟨⟨htx,hx.2.le.trans hv.1.2⟩,hx'⟩)

end Transfer
