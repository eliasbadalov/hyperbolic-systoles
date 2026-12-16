import EveryGenus37.SlitShort
import Transfer.Sew.MetricPathVariation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
A return of cost less than half the period is boundary-parallel.
Close it up by either shortest boundary path, then contract the short
loop in the simultaneous cut space. This also bounds the cost of the
relative replacement, including winding.
-/

open Set
open scoped UpperHalfPlane unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit

variable {ι : Type*} {L : ℝ} {W : ι → Frames}

def down (W : ι → Frames) (L : ℝ) : C(Many W L, ℍ) :=
  ⟨fun x => x.val.1, continuous_fst.comp continuous_subtype_val⟩

theorem path_cost_trans {E M : Type*} [TopologicalSpace E] [MetricSpace M] (p : C(E,M))
    {x y z : E} (f : Path x y) (g : Path y z) :
    eVariationOn (fun t => p (f.trans g t)) univ =
      eVariationOn (fun t => p (f t)) univ + eVariationOn (fun t => p (g t)) univ := by
  have h := SystolicGrowth.Sewn.eVariationOn_path_trans
    (f.map p.continuous) (g.map p.continuous)
  rw [← Path.map_trans] at h
  exact h

theorem circle_arc (hL : 0 < L) (q r : AddCircle L) :
    ∃ b : Path q r, eVariationOn b univ ≤ ENNReal.ofReal (L / 2) := by
  let : Fact (0 < L) := ⟨hL⟩
  obtain ⟨d, hd, e⟩ : r - q ∈ ((↑) : ℝ → AddCircle L) '' Icc (-(L / 2)) (-(L / 2) + L) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨a, _, ha⟩ := AddCircle.eq_coe_Ico q
  let b := (wrap L).comp (line a (a + d))
  have h0 : b 0 = q := by simpa [b,wrap,line] using ha
  have h1 : b 1 = r := by
    simp [b,wrap,line,ha,e,add_comm]
  refine ⟨⟨b,h0,h1⟩,(line_variation L a (a + d)).trans ?_⟩
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm, add_sub_cancel_left, abs_le]
  exact ⟨hd.1,by linarith [hd.2]⟩

theorem boundary_cost [DecidableEq ι] (hL : 0 < L) (hd : DisjointCuts W L)
    (i : ι) (b : I → AddCircle L) :
    eVariationOn (fun t => (boundaryMany hL hd i (b t)).val.1) univ ≤ eVariationOn b univ := by
  have cmp (s t : I) :
      edist (boundaryMany hL hd i (b s)).val.1 (boundaryMany hL hd i (b t)).val.1 ≤
        edist (b s) (b t) := by
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    change dist (path (W i) ‖b s‖) (path (W i) ‖b t‖) ≤ _
    rw [path_isometry, Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  apply iSup_le
  rintro ⟨n,⟨u,hu,hmem⟩⟩
  exact (Finset.sum_le_sum (fun _ _ => cmp _ _)).trans (eVariationOn.sum_le hu hmem)

theorem cancel_loop {E : Type*} [TopologicalSpace E] {x y : E} (c : Path x y) (d : Path y x)
    (h : (c.trans d).Homotopic (Path.refl x)) : c.Homotopic d.symm :=
  (Path.Homotopic.trans_refl c).symm.trans <|
    ((Path.Homotopic.refl c).hcomp (Path.Homotopic.trans_symm d).symm).trans <|
    (Path.Homotopic.trans_assoc c d d.symm).symm.trans <|
    (h.hcomp (Path.Homotopic.refl d.symm)).trans (Path.Homotopic.refl_trans d.symm)

theorem half_sum (hL : 0 < L) : ENNReal.ofReal (L/2) + ENNReal.ofReal (L/2) =
    ENNReal.ofReal L := by
  rw [← ENNReal.ofReal_add (half_pos hL).le (half_pos hL).le, add_halves]

theorem short_parallel [DecidableEq ι] (hL : 0 < L) (sep : Spaced W L)
    (hd : DisjointCuts W L) (i : ι) (q r : AddCircle L)
    (c : Path (boundaryMany hL hd i q) (boundaryMany hL hd i r))
    (hc : eVariationOn (fun t => (c t).val.1) univ < ENNReal.ofReal (L/2)) :
    ∃ b : C(I,AddCircle L),
      c.toContinuousMap.HomotopicRel ((boundaryMany hL hd i).comp b) {0,1} ∧
      eVariationOn b univ ≤ eVariationOn (fun t => (c t).val.1) univ := by
  obtain ⟨b,hb⟩ := circle_arc hL r q
  let d := b.map (boundaryMany hL hd i).continuous
  have len : eVariationOn (fun t => ((c.trans d) t).val.1) univ < ENNReal.ofReal L := by
    rw [← half_sum hL, show eVariationOn (fun t => ((c.trans d) t).val.1) univ = _ from
      path_cost_trans (down W L) c d]
    have hd' := (boundary_cost hL hd i b).trans hb
    exact ENNReal.add_lt_add_of_lt_of_le (hd'.trans_lt ENNReal.ofReal_lt_top).ne hc hd'
  have hn := short_contracts hL sep (c.trans d).toContinuousMap
    ((c.trans d).source.trans (c.trans d).target.symm) len
  have hbase : (c.trans d).toContinuousMap 0 = boundaryMany hL hd i q := (c.trans d).source
  rw [hbase] at hn
  have rel := cancel_loop c d hn
  obtain ⟨a,e,he,_,hl,hk⟩ :=
    replace_return hL hd i c.toContinuousMap b.symm.toContinuousMap rel
  exact ⟨_,he,hl.trans hk⟩

end EveryGenus37.Slit

