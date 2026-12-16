import EveryGenus37.SlitBudget
import Mathlib.Analysis.Normed.Affine.Convex

/-!
The cost bound on each closed sector of a chart passes to the full chart.
A crossing of the dividing line splits a straight chord without increasing
Euclidean length. The estimate can be applied twice at a tip. Only the
endpoint-relative homotopy class of the resulting path matters.
-/

open Set Metric
open scoped UpperHalfPlane unitInterval
noncomputable section
namespace EveryGenus37.Slit

variable {Z : Type*} [TopologicalSpace Z] {D : Edges (@id Z)}
  {e : OpenPartialHomeomorph Z ℂ} {U : Set ℂ} {B : ℝ}

def Chord (D : Edges (@id Z)) (e : OpenPartialHomeomorph Z ℂ) (x y : ℂ) (d : ℝ) : Prop :=
  ∃ p : Path (e.symm x) (e.symm y), (∀ t, p t ∈ e.source) ∧
    Budget D (Path.Homotopic.Quotient.mk p) d

def Chords (D : Edges (@id Z)) (e : OpenPartialHomeomorph Z ℂ) (U : Set ℂ) (B : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Chord D e x y (B * dist x y)

theorem Chord.combine {x y z : ℂ} (p : Chord D e x y (B * dist x y))
    (q : Chord D e y z (B * dist y z)) (h : y ∈ _root_.segment ℝ x z) :
    Chord D e x z (B * dist x z) := by
  obtain ⟨a,ha,ca⟩ := p
  obtain ⟨b,hb,cb⟩ := q
  refine ⟨a.trans b,?_,?_⟩
  · intro t
    have ht : (a.trans b) t ∈ range a ∪ range b := by
      rw [← Path.trans_range]
      exact mem_range_self t
    exact union_subset (range_subset_iff.mpr ha) (range_subset_iff.mpr hb) ht
  · rw [← dist_add_dist_of_mem_segment h,mul_add,Path.Homotopic.Quotient.mk_trans]
    exact ca.trans cb

theorem chords_split (hU : Convex ℝ U) {l : ℂ → ℝ} (hl : Continuous l)
    (hp : Chords D e (U ∩ {z | 0 ≤ l z}) B)
    (hm : Chords D e (U ∩ {z | l z ≤ 0}) B) :
    Chords D e U B := by
  intro x hx y hy
  have hc := (convex_segment (𝕜 := ℝ) x y).isPreconnected
  have hs := hU.segment_subset hx hy
  rcases le_total 0 (l x) with h | h <;> rcases le_total 0 (l y) with k | k
  · exact hp x ⟨hx,h⟩ y ⟨hy,k⟩
  · obtain ⟨z,hz,he⟩ := hc.intermediate_value (right_mem_segment ..) (left_mem_segment ..)
      hl.continuousOn (show (0:ℝ) ∈ Icc (l y) (l x) from ⟨k,h⟩)
    exact (hp x ⟨hx,h⟩ z ⟨hs hz,he.ge⟩).combine (hm z ⟨hs hz,he.le⟩ y ⟨hy,k⟩) hz
  · obtain ⟨z,hz,he⟩ := hc.intermediate_value (left_mem_segment ..) (right_mem_segment ..)
      hl.continuousOn (show (0:ℝ) ∈ Icc (l x) (l y) from ⟨h,k⟩)
    exact (hm x ⟨hx,h⟩ z ⟨hs hz,he.le⟩).combine (hp z ⟨hs hz,he.ge⟩ y ⟨hy,k⟩) hz
  exact hm x ⟨hx,h⟩ y ⟨hy,k⟩

theorem chart_homotopic (hU : Convex ℝ e.target) {x y : Z} (p q : Path x y)
    (hp : ∀ t, p t ∈ e.source) (hq : ∀ t, q t ∈ e.source) : p.Homotopic q := by
  let u (v : I × I) := (1 - (v.1:ℝ)) • e (p v.2) + (v.1:ℝ) • e (q v.2)
  have cp : Continuous (fun t => e (p t)) :=
    e.continuousOn.comp_continuous p.continuous hp
  have cq : Continuous (fun t => e (q t)) :=
    e.continuousOn.comp_continuous q.continuous hq
  have cu : Continuous u :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (cp.comp continuous_snd) |>.add
      ((continuous_subtype_val.comp continuous_fst).smul (cq.comp continuous_snd))
  have hu (v : I × I) : u v ∈ e.target :=
    hU (e.map_source (hp v.2)) (e.map_source (hq v.2))
      (sub_nonneg.mpr v.1.property.2) v.1.property.1 (sub_add_cancel _ _)
  refine ⟨{ toFun := e.symm ∘ u
            continuous_toFun := e.continuousOn_symm.comp_continuous cu hu
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    simpa [u] using e.left_inv (hp t)
  · intro t
    simpa [u] using e.left_inv (hq t)
  · intro t x hx
    change e.symm ((1 - (t:ℝ)) • e (p x) + (t:ℝ) • e (q x)) = p x
    have he : q x = p x := by
      rcases hx with rfl | hx
      · rw [q.source,p.source]
      · rw [mem_singleton_iff] at hx
        subst x
        rw [q.target,p.target]
    rw [he,← add_smul,sub_add_cancel,one_smul,e.left_inv (hp x)]

theorem Chord.bound {x y : Z} {d : ℝ} (h : Chord D e (e x) (e y) d)
    (hU : Convex ℝ e.target) (p : Path x y) (hp : ∀ t, p t ∈ e.source) :
    Budget D (Path.Homotopic.Quotient.mk p) d := by
  have hx : x ∈ e.source := p.source ▸ hp 0
  have hy : y ∈ e.source := p.target ▸ hp 1
  obtain ⟨q,hq,cq⟩ := h
  let r := q.cast (e.left_inv hx).symm (e.left_inv hy).symm
  have hr : ∀ t, r t ∈ e.source := hq
  rw [Path.Homotopic.Quotient.eq.mpr (chart_homotopic hU p r hp hr)]
  exact cq.cast _ _

end EveryGenus37.Slit

