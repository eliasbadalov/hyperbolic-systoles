import EveryGenus37.SlitPushTopology
import EveryGenus37.SlitFill

/-!
A single loop can be pushed off one doubled boundary circle keeping the
diameter strictly below L/2. The supports exclude other slits and the
homotopy stays in the entire cut model. No control of pushed length
is needed because the subsequent contraction uses diameter alone.
-/

open Set Metric
open scoped UpperHalfPlane unitInterval

noncomputable section
namespace EveryGenus37.Slit

private theorem uniform_interval {A : Type*} [TopologicalSpace A] {K : Set A}
    (hk : IsCompact K) {P : Set (ℝ × A)} (hp : IsOpen P)
    (h : ∀ a ∈ K, ((0:ℝ),a) ∈ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ a ∈ K, (t,a) ∈ P := by
  have sub : ({0}:Set ℝ) ×ˢ K ⊆ P := by
    rintro ⟨t,a⟩ ⟨ht,ha⟩
    change t = 0 at ht
    subst t
    exact h _ ha
  obtain ⟨U,V,hU,_,hu,hv,h'⟩ := generalized_tube_lemma isCompact_singleton hk hp sub
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hU 0 (hu rfl)
  refine ⟨ε / 2, half_pos hε, fun t ht a ha => h' ⟨he ?_,hv ha⟩⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt (half_lt_self hε)

private theorem small_shifts {f : ℝ × I → ℍ} (hf : Continuous f)
    {K : Set I} (hk : IsClosed K) {D : Set ℍ} (hd : IsClosed D)
    (ha : ∀ x ∈ K, f (0,x) ∉ D) {L : ℝ}
    (hn : ∀ x y, dist (f (0,x)) (f (0,y)) < L / 2) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Icc 0 δ, ∀ x ∈ K, f (t,x) ∉ D) ∧
      ∀ x y, dist (f (δ,x)) (f (δ,y)) < L / 2 := by
  let P := {p : ℝ × (I × I) | dist (f (p.1,p.2.1)) (f (p.1,p.2.2)) < L / 2}
  have hp : IsOpen P := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨a,ha',hs⟩ := uniform_interval hk.isCompact (hd.isOpen_compl.preimage hf) ha
  obtain ⟨b,hb,ht⟩ := uniform_interval isCompact_univ hp (fun p _ => hn p.1 p.2)
  have hm := lt_min ha' hb
  exact ⟨_,hm, fun t h => hs t ⟨h.1,h.2.trans (min_le_left a b)⟩,
    fun x y => ht _ ⟨hm.le,min_le_right a b⟩ (x,y) (mem_univ _)⟩

variable {ι : Type*} {L : ℝ} {W : ι → Frames}

def Narrow (c : C(I, Many W L)) : Prop :=
  ∀ s t, dist (c s).val.1 (c t).val.1 < L / 2

def ClosedLoop {E : Type*} [TopologicalSpace E] (c : C(I,E)) := c 0 = c 1

theorem push_loop (hL : 0 < L) (sep : Spaced W L) (i : ι)
    (c : C(I, Many W L)) (hc : ClosedLoop c) (hn : Narrow c) :
    ∃ d : C(I, Many W L), c.HomotopicWith d ClosedLoop ∧ ClosedLoop d ∧ Narrow d ∧
      (∀ x, (d x).val.1 ∉ slitSet (W i) (L / 2)) ∧
      (∀ x, (d x).val.1 ∈ others W L i → d x = c x) := by
  have hs := compact_slit (W i) (L / 2)
  have hd := others_closed hL sep i
  obtain ⟨A,_,hA,hsub,hdisj⟩ := exists_compact_closed_between hs hd.isOpen_compl
    (others_disjoint hL sep i).symm.subset_compl_left
  obtain ⟨φ,h1,h0,_,hφ⟩ := exists_continuous_one_zero_of_isCompact hs
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hsub)
  let z (x : I) := (c x).val.1
  have hz : Continuous z := continuous_fst.comp (continuous_subtype_val.comp c.continuous)
  let K := z ⁻¹' A
  have hk : IsClosed K := hA.preimage hz
  let f (p : ℝ × I) := shift i (c p.2) (p.1 * φ (z p.2))
  have hf : Continuous f := pushed_continuous (W i)
    (hz.comp continuous_snd) ((continuous_apply i).comp
      (continuous_snd.comp (continuous_subtype_val.comp (c.continuous.comp continuous_snd))))
    (continuous_fst.mul (φ.continuous.comp (hz.comp continuous_snd)))
  have hf0 (x : I) : f (0,x) = z x := by
    change shift i (c x) (0 * φ (z x)) = z x
    rw [zero_mul, shift, pushed_zero]
  have ha (x : I) (hx : x ∈ K) : f (0,x) ∉ others W L i := by rw [hf0]; exact hdisj hx
  have hdiam (x y : I) : dist (f (0,x)) (f (0,y)) < L / 2 := by rw [hf0,hf0]; exact hn x y
  obtain ⟨δ,hδ,havoid,hdiam'⟩ := small_shifts hf hk hd ha hdiam
  let r (p : I × I) := (p.1 : ℝ) * δ * φ (z p.2)
  have hr : Continuous r :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      (φ.continuous.comp (hz.comp continuous_snd))
  have hnonneg (p : I × I) : 0 ≤ r p :=
    mul_nonneg (mul_nonneg p.1.property.1 hδ.le) (hφ _).1
  have hk' (p : I × I) (h : r p ≠ 0) : p.2 ∈ K := by
    by_contra hn'
    have he : φ (z p.2) = 0 := h0 (show z p.2 ∈ (interior A)ᶜ from
      fun hx => hn' (show z p.2 ∈ A from interior_subset hx))
    exact h (by unfold r; rw [he,mul_zero])
  have safe (p : I × I) (h : p.2 ∈ K) :
      shift i (c p.2) (r p) ∉ others W L i :=
    havoid _ ⟨mul_nonneg p.1.property.1 hδ.le,
      (mul_le_mul_of_nonneg_right p.1.property.2 hδ.le).trans_eq (one_mul _)⟩ _ h
  let F (p : I × I) := perturb i (c p.2) (r p)
  have hF : Continuous F := perturb_continuous hL i (c.continuous.comp continuous_snd)
    hr hnonneg (hk.preimage continuous_snd) hk' (fun p h j hj hx =>
      safe p h (mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩))
  let d : C(I, Many W L) := ⟨fun x => F (1,x), hF.comp (continuous_const.prodMk continuous_id)⟩
  have cl (t : I) : F (t,0) = F (t,1) := by
    change c 0 = c 1 at hc
    simp only [F, r, z, hc]
  have endpt (x : I) : (d x).val.1 = f (δ,x) := by
    change shift i (c x) ((1 : ℝ) * δ * φ (z x)) = _
    rw [one_mul]
  refine ⟨d,⟨{ toFun := F, continuous_toFun := hF,
               map_zero_left := ?_, map_one_left := fun _ => rfl,
               prop' := cl }⟩, cl 1, ?_, ?_, ?_⟩
  · intro x
    change perturb i (c x) ((0 : ℝ) * δ * φ (z x)) = c x
    rw [zero_mul, zero_mul, perturb_zero]
  · intro x y
    rw [endpt, endpt]
    exact hdiam' _ _
  · intro x
    by_cases h : r (1,x) = 0
    · have he : d x = c x := by change perturb i (c x) (r (1,x)) = _; rw [h,perturb_zero]
      rw [he]
      intro hx
      have hφ1 : φ (z x) = 1 := h1 hx
      change (1 : ℝ) * δ * φ (z x) = 0 at h
      rw [one_mul, hφ1, mul_one] at h
      exact hδ.ne' h
    exact pushed_away hL ((c x).property i) ((hnonneg (1,x)).lt_of_ne (Ne.symm h))
  · intro x h
    have he : r (1,x) = 0 := by
      by_contra hh
      exact safe (1,x) (hk' (1,x) hh) h
    change perturb i (c x) (r (1,x)) = _
    rw [he,perturb_zero]

end EveryGenus37.Slit

