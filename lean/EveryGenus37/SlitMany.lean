import EveryGenus37.SlitReturn

/-!
All cuts are kept simultaneously. Forgetting every boundary coordinate
except the selected one gives the single-cut model used in the winding
estimate. A path replaced by the straight winding lift stays relatively
homotopic in the full cut space, with every other cut still present.
-/

open Set
open scoped UpperHalfPlane unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit

variable {ι : Type*} {W : ι → Frames} {L : ℝ}

def Many (W : ι → Frames) (L : ℝ) : Set (ℍ × (ι → AddCircle L)) :=
  {p | ∀ i, (p.1,p.2 i) ∈ Cut (W i) L}

def forget (W : ι → Frames) (L : ℝ) (i : ι) : C(Many W L, Cut (W i) L) where
  toFun p := ⟨(p.val.1,p.val.2 i), p.property i⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

def canonical (w : Frames) (L : ℝ) (z : ℍ) : AddCircle L :=
  if 0 ≤ (w⁻¹ • z).re then (param w L z : AddCircle L) else -(param w L z : AddCircle L)

theorem canonical_mem (w : Frames) (L : ℝ) (z : ℍ) : (z, canonical w L z) ∈ Cut w L := by
  unfold canonical
  split
  · exact Or.inl ⟨by assumption, rfl⟩
  · next h => exact Or.inr ⟨(lt_of_not_ge h).le, rfl⟩

private theorem signs_agree {w : Frames} {z : ℍ} (hL : 0 < L)
    (hz : ∀ s ∈ Icc 0 (L / 2), z ≠ path w s) (he : 0 = (w⁻¹ • z).re) :
    (param w L z : AddCircle L) = -(param w L z : AddCircle L) := by
  let t := Real.log (w⁻¹ • z).im
  have eq : z = path w t := by
    rw [path, ← inv_smul_eq_iff]
    exact UpperHalfPlane.ext_re_im he.symm (Real.exp_log (w⁻¹ • z).im_pos).symm
  have ht : t ≤ 0 ∨ L / 2 ≤ t := by
    by_contra! h
    exact hz _ ⟨h.1.le, h.2.le⟩ eq
  rw [eq]
  exact before_after w hL ht

theorem canonical_unique {w : Frames} {z : ℍ} (hL : 0 < L)
    (hz : ∀ s ∈ Icc 0 (L / 2), z ≠ path w s) {q : AddCircle L}
    (hq : (z,q) ∈ Cut w L) : canonical w L z = q := by
  simp only [Cut, mem_ofPred_eq] at hq
  rcases hq with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ite_eq_left h
  unfold canonical
  split
  · next h' => exact signs_agree hL hz (le_antisymm h' h)
  · rfl

theorem canonical_continuous {T : Type*} [TopologicalSpace T] (w : Frames) (hL : 0 < L)
    {f : T → ℍ} (hf : Continuous f) (havoid : ∀ t s, s ∈ Icc 0 (L / 2) → f t ≠ path w s) :
    Continuous (fun t => canonical w L (f t)) := by
  have hp := (wrap L).continuous.comp ((param_continuous w L).comp hf)
  exact hp.if_le hp.neg continuous_const
    (UpperHalfPlane.continuous_re.comp (hf.const_smul w⁻¹))
    (fun t he => signs_agree hL (havoid t) he)

def DisjointCuts (W : ι → Frames) (L : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ s ∈ Icc 0 (L / 2), ∀ t ∈ Icc 0 (L / 2), path (W i) s ≠ path (W j) t

private def traceOn [DecidableEq ι] (W : ι → Frames) (i : ι)
    (q : AddCircle L) (j : ι) : AddCircle L :=
  if j = i then q else canonical (W j) L (path (W i) ‖q‖)

/-- The entire boundary, including the other cuts' coordinates. -/
def boundaryMany [DecidableEq ι] (hL : 0 < L) (hd : DisjointCuts W L)
    (i : ι) : C(AddCircle L, Many W L) where
  toFun q := ⟨(path (W i) ‖q‖, traceOn W i q), by
    intro j
    change (path (W i) ‖q‖, traceOn W i q j) ∈ Cut (W j) L
    by_cases h : j = i
    · subst j
      rw [traceOn, ite_eq_left rfl]
      exact (bank (W i) hL q).property
    · rw [traceOn, ite_eq_right h]
      exact canonical_mem _ _ _⟩
  continuous_toFun := by
    have hp : Continuous (fun q : AddCircle L => path (W i) ‖q‖) :=
      (Isometry.of_dist_eq (path_isometry (W i))).continuous.comp continuous_norm
    refine Continuous.subtype_mk (hp.prodMk (continuous_pi ?_)) _
    intro j
    by_cases h : j = i
    · simp only [traceOn, ite_eq_left h]
      exact continuous_id
    · have ha (q : AddCircle L) : ‖q‖ ∈ Icc 0 (L / 2) :=
        ⟨norm_nonneg _, by simpa only [abs_of_pos hL] using
          AddCircle.norm_le_half_period L (x := q) hL.ne'⟩
      simpa only [traceOn, ite_eq_right h] using
        canonical_continuous (W j) hL hp (fun q => hd i j (Ne.symm h) _ (ha q))

theorem forget_boundary [DecidableEq ι] (hL : 0 < L) (hd : DisjointCuts W L) (i : ι) :
    (forget W L i).comp (boundaryMany hL hd i) = boundary (W i) hL := by
  ext q
  · rfl
  · change traceOn W i q i = q
    exact ite_eq_left rfl

theorem replace_return [DecidableEq ι] (hL : 0 < L) (hd : DisjointCuts W L) (i : ι)
    (c : C(I, Many W L)) (b : C(I, AddCircle L))
    (h : c.HomotopicRel ((boundaryMany hL hd i).comp b) {0,1}) :
    ∃ a d : ℝ,
      c.HomotopicRel ((boundaryMany hL hd i).comp ((wrap L).comp (line a d))) {0,1} ∧
      b.HomotopicRel ((wrap L).comp (line a d)) {0,1} ∧
      eVariationOn ((wrap L).comp (line a d)) univ ≤ edist a d ∧
      edist a d ≤ eVariationOn (fun t => (c t).val.1) univ := by
  have hf := h.comp_continuousMap (forget W L i)
  rw [← ContinuousMap.comp_assoc, forget_boundary] at hf
  obtain ⟨a,d,hb,ha,hc⟩ := straighten_return hL _ _ hf
  exact ⟨a, d, h.trans (hb.comp_continuousMap _), hb, ha, hc⟩

end EveryGenus37.Slit

