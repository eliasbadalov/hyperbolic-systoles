import EveryGenus37.SlitCut

/-! Replace a boundary-parallel return by the straight arc on the winding
cover. The prescribed boundary path is retained up to homotopy relative
to both endpoints, even when its winding is nonzero. -/

open Set
open scoped UpperHalfPlane unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit

def line (a b : ℝ) : C(I, ℝ) := ⟨fun t => a + (b - a) * t, by fun_prop⟩

def wrap (L : ℝ) : C(ℝ, AddCircle L) :=
  ⟨(↑), (AddCircle.isCoveringMap_coe L).continuous⟩

theorem line_homotopy (f : C(I, ℝ)) :
    f.HomotopicRel (line (f 0) (f 1)) {0,1} := by
  let g := line (f 0) (f 1)
  have endpts (x : I) (hx : x ∈ ({0,1} : Set I)) : g x = f x := by
    rcases hx with rfl | hx
    · simp [g, line]
    · rw [mem_singleton_iff] at hx
      subst x
      simp [g, line]
  refine ⟨{ toFun := fun p => f p.2 + (g p.2 - f p.2) * (p.1 : ℝ)
            continuous_toFun := by fun_prop
            map_zero_left := by intro x; simp
            map_one_left := by intro x; simp [g]
            prop' := ?_ }⟩
  intro t x hx
  change f x + (g x - f x) * (t : ℝ) = f x
  rw [endpts x hx, sub_self, zero_mul, add_zero]

theorem line_variation (L a b : ℝ) :
    eVariationOn ((wrap L).comp (line a b)) univ ≤ edist a b := by
  let v : I → ℝ := fun t => |b - a| * t
  have hv : MonotoneOn v univ :=
    fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hv' : eVariationOn v univ = edist a b := by
    have h := hv.eVariationOn_eq (mem_univ (0 : I)) (mem_univ (1 : I))
    rw [univ_inter, ← unitInterval.univ_eq_Icc] at h
    rw [h, edist_dist, Real.dist_eq, abs_sub_comm]
    simp [v]
  have hcmp (x y : I) : edist ((wrap L).comp (line a b) x) ((wrap L).comp (line a b) y) ≤
      edist (v x) (v y) := by
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    change dist ((line a b x : ℝ) : AddCircle L) ((line a b y : ℝ) : AddCircle L) ≤ _
    rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq]
    refine (show ‖((line a b x - line a b y : ℝ) : AddCircle L)‖ ≤
      ‖line a b x - line a b y‖ from QuotientAddGroup.norm_mk_le_norm).trans_eq ?_
    simp only [line, ContinuousMap.coe_mk, v, Real.norm_eq_abs, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul, abs_abs]
  rw [← hv']
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hmem⟩⟩
  exact (Finset.sum_le_sum (fun _ _ => hcmp _ _)).trans (eVariationOn.sum_le hu hmem)

def boundary (w : Frames) {L : ℝ} (hL : 0 < L) : C(AddCircle L, Cut w L) :=
  ⟨bank w hL, bank_continuous w hL⟩

theorem straighten_return {w : Frames} {L : ℝ} (hL : 0 < L)
    (c : C(I, Cut w L)) (b : C(I, AddCircle L))
    (h : c.HomotopicRel ((boundary w hL).comp b) {0,1}) :
    ∃ a d : ℝ, b.HomotopicRel ((wrap L).comp (line a d)) {0,1} ∧
      eVariationOn ((wrap L).comp (line a d)) univ ≤ edist a d ∧
      edist a d ≤ eVariationOn (fun t => (c t).val.1) univ := by
  let r : C(Cut w L, AddCircle L) := ⟨retract, retract_continuous⟩
  let : Fact (0 < L) := ⟨hL⟩
  obtain ⟨a, _, ha⟩ := AddCircle.eq_coe_Ico (r (c 0))
  obtain ⟨u, hu, _, he, hcost⟩ := cut_lift_cost hL c.continuous ha.symm
  let U : C(I, ℝ) := ⟨u, hu⟩
  have eq : (wrap L).comp U = r.comp c := ContinuousMap.ext he
  have hb : (r.comp c).HomotopicRel b {0,1} := h.comp_continuousMap r
  refine ⟨u 0, u 1, hb.symm.trans ?_, line_variation _ _ _, hcost⟩
  rw [← eq]
  exact (line_homotopy U).comp_continuousMap (wrap L)

end EveryGenus37.Slit

