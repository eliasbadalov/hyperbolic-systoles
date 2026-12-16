import EveryGenus37.SlitPush

/-! The push is continuous for all the doubled bank coordinates.
At the active cut use the two original closed sheets. At another cut
the entire support lies in the complement of that slit, where its
canonical coordinate is continuous. -/

open Set
open scoped UpperHalfPlane
noncomputable section
namespace EveryGenus37.Slit

variable {ι A : Type*} [TopologicalSpace A] {L : ℝ} {W : ι → Frames}

def newSign (w : Frames) (q : AddCircle L) (z : ℍ) (r : ℝ) : AddCircle L :=
  if r = 0 then q else canonical w L z

theorem newSign_active (hL : 0 < L) (w : Frames) {z : A → ℍ} {q : A → AddCircle L}
    {r : A → ℝ} (hz : Continuous z) (hq : Continuous q) (hr : Continuous r)
    (hn : ∀ x, 0 ≤ r x) (h : ∀ x, (z x, q x) ∈ Cut w L) :
    Continuous (fun x => newSign w (q x) (pushed w (z x) (q x) (r x)) (r x)) := by
  let U := {x | 0 ≤ (w⁻¹ • z x).re} ∩ {x | q x = (param w L (z x) : AddCircle L)}
  let V := {x | (w⁻¹ • z x).re ≤ 0} ∩ {x | q x = -(param w L (z x) : AddCircle L)}
  have hs := UpperHalfPlane.continuous_re.comp (hz.const_smul w⁻¹)
  have hp := (wrap L).continuous.comp ((param_continuous w L).comp hz)
  have hu : IsClosed U := (isClosed_le continuous_const hs).inter (isClosed_eq hq hp)
  have hv : IsClosed V := (isClosed_le hs continuous_const).inter (isClosed_eq hq hp.neg)
  have heq : U ∪ V = univ := eq_univ_of_forall h
  have hc := (wrap L).continuous.comp
    ((param_continuous w L).comp (pushed_continuous w hz hq hr))
  rw [← continuousOn_univ, ← heq]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hu hv
  · refine hc.continuousOn.congr ?_
    intro x hx
    change newSign w _ _ _ = (param w L (pushed w (z x) (q x) (r x)) : AddCircle L)
    unfold newSign
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0, h0, pushed_zero]; exact hx.2
    rw [ite_eq_right h0]
    have hs' := pushed_away hL (h x) ((hn x).lt_of_ne (Ne.symm h0))
    refine canonical_unique hL (fun s hs'₀ he => hs' ⟨s,hs'₀,he.symm⟩) (Or.inl ⟨?_,rfl⟩)
    change 0 ≤ (w⁻¹ • pushed w (z x) (q x) (r x)).re
    rw [pushed_side, hx.2]
    exact add_nonneg hx.1 (mul_nonneg (hn x) (amplitude_pos_bank hL _ _))
  · refine hc.neg.continuousOn.congr ?_
    intro x hx
    change newSign w _ _ _ = -(param w L (pushed w (z x) (q x) (r x)) : AddCircle L)
    unfold newSign
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0, h0, pushed_zero]; exact hx.2
    rw [ite_eq_right h0]
    have hs' := pushed_away hL (h x) ((hn x).lt_of_ne (Ne.symm h0))
    refine canonical_unique hL (fun s hs'₀ he => hs' ⟨s,hs'₀,he.symm⟩) (Or.inr ⟨?_,rfl⟩)
    change (w⁻¹ • pushed w (z x) (q x) (r x)).re ≤ 0
    rw [pushed_side, hx.2]
    exact add_nonpos hx.1 (mul_nonpos_of_nonneg_of_nonpos (hn x) (amplitude_neg_bank hL _ _))

def shift (i : ι) (p : Many W L) (r : ℝ) :=
  pushed (W i) p.val.1 (p.val.2 i) r

def perturb (i : ι) (p : Many W L) (r : ℝ) : Many W L :=
  ⟨(shift i p r,fun j => newSign (W j) (p.val.2 j) (shift i p r) r), by
    intro j
    change (shift i p r, newSign (W j) (p.val.2 j) (shift i p r) r) ∈ Cut (W j) L
    unfold newSign
    by_cases h : r = 0
    · rw [ite_eq_left h, h, shift, pushed_zero]
      exact p.property j
    · rw [ite_eq_right h]; exact canonical_mem _ _ _⟩

theorem perturb_zero (i : ι) (p : Many W L) : perturb i p 0 = p := by
  apply Subtype.ext
  exact Prod.ext (pushed_zero _ _ _) (funext (fun _ => ite_eq_left rfl))

theorem perturb_continuous (hL : 0 < L) (i : ι) {p : A → Many W L} {r : A → ℝ}
    (hp : Continuous p) (hr : Continuous r) (hn : ∀ x, 0 ≤ r x)
    {K : Set A} (hk : IsClosed K) (hs : ∀ x, r x ≠ 0 → x ∈ K)
    (ha : ∀ x ∈ K, ∀ j, j ≠ i → shift i (p x) (r x) ∉ slitSet (W j) (L / 2)) :
    Continuous (fun x => perturb i (p x) (r x)) := by
  have hz := continuous_fst.comp (continuous_subtype_val.comp hp)
  have hq (j : ι) := (continuous_apply j).comp (continuous_snd.comp (continuous_subtype_val.comp hp))
  have hc : Continuous (fun x => shift i (p x) (r x)) :=
    pushed_continuous (W i) hz (hq i) hr
  refine Continuous.subtype_mk (hc.prodMk (continuous_pi ?_)) _
  intro j
  by_cases hij : j = i
  · subst j
    exact newSign_active hL (W i) hz (hq i) hr hn (fun x => (p x).property i)
  let Z := {x | r x = 0}
  have he : Z ∪ K = univ :=
    eq_univ_of_forall fun x => or_iff_not_imp_left.mpr (hs x)
  change Continuous (fun x => newSign (W j) ((p x).val.2 j) (shift i (p x) (r x)) (r x))
  rw [← continuousOn_univ, ← he]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq hr continuous_const) hk
  · exact (hq j).continuousOn.congr (fun _ h => ite_eq_left h)
  · have hh : ContinuousOn (fun x => canonical (W j) L (shift i (p x) (r x))) K :=
      continuousOn_iff_continuous_domRestrict.mpr (canonical_continuous (W j) hL
        (hc.comp continuous_subtype_val) (fun x s h he' => ha x.val x.property j hij ⟨s,h,he'.symm⟩))
    refine hh.congr ?_
    intro x hx
    simp only [newSign]
    split
    · next h =>
      symm
      refine canonical_unique hL (fun s hs' he' => ha x hx j hij ⟨s,hs',he'.symm⟩) ?_
      rw [h, shift, pushed_zero]
      exact (p x).property j
    · rfl

end EveryGenus37.Slit

