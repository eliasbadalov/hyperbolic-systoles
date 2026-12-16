import EveryGenus37.SlitFlow
import Mathlib.Topology.UrysohnsLemma

/-!
Removing one slit from a compact filling that misses at least one tip.
The slide changes only the logarithmic height in straightened coordinates.
A compactness argument keeps the entire slide away from every other slit.
-/

open Set Real
open scoped UpperHalfPlane unitInterval

noncomputable section
namespace EveryGenus37.Slit

def slitSet (w : Frames) (b : ℝ) : Set ℍ := path w '' Icc 0 b

theorem compact_slit (w : Frames) (b : ℝ) : IsCompact (slitSet w b) :=
  isCompact_Icc.image (Isometry.of_dist_eq (path_isometry w)).continuous

def axis (w : Frames) (z : ℍ) : ℝ := log (w⁻¹ • z).im

theorem continuous_axis (w : Frames) : Continuous (axis w) :=
  (UpperHalfPlane.continuous_im.comp (continuous_const_smul w⁻¹)).log
    (fun z => (w⁻¹ • z).im_ne_zero)

theorem axis_path (w : Frames) (s : ℝ) : axis w (path w s) = s := by
  rw [axis, path, inv_smul_smul]
  exact Real.log_exp _

def interp (s d : ℝ) (t : I) : ℝ := (1 - (t : ℝ)) * s + t * d

theorem interp_bounds (s d : ℝ) (t : I) :
    min s d ≤ interp s d t ∧ interp s d t ≤ max s d := by
  unfold interp
  rcases le_total s d with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith [t.property.1, t.property.2]
  rw [min_eq_right h, max_eq_left h]
  constructor <;> nlinarith [t.property.1, t.property.2]

def slide (w : Frames) (z : ℍ) (d : ℝ) (t : I) : ℍ :=
  w • (⟨⟨(w⁻¹ • z).re, exp (interp (axis w z) d t)⟩, exp_pos _⟩ : ℍ)

theorem continuous_slide {A : Type*} [TopologicalSpace A] (w : Frames)
    {f : A → ℍ} {d : A → ℝ} {t : A → I} (hf : Continuous f)
    (hd : Continuous d) (ht : Continuous t) :
    Continuous (fun a => slide w (f a) (d a) (t a)) := by
  unfold slide
  refine Continuous.const_smul ?_ w
  apply Continuous.upperHalfPlaneMk
  have ha := (continuous_axis w).comp hf
  have ht' : Continuous (fun a => (t a : ℝ)) := continuous_subtype_val.comp ht
  have hy : Continuous (fun a => exp (interp (axis w (f a)) (d a) (t a))) :=
    Real.continuous_exp.comp (((continuous_const.sub ht').mul ha).add (ht'.mul hd))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((UpperHalfPlane.continuous_re.comp (hf.const_smul w⁻¹)).prodMk hy)

theorem slide_zero (w : Frames) (z : ℍ) (d : ℝ) : slide w z d 0 = z := by
  rw [slide, smul_eq_iff_eq_inv_smul]
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · rfl
  change exp (interp (axis w z) d 0) = (w⁻¹ • z).im
  simp [interp, axis, exp_log (w⁻¹ • z).im_pos]

theorem slide_path (w : Frames) (s d : ℝ) (t : I) :
    slide w (path w s) d t = path w (interp s d t) := by
  unfold slide path
  apply congrArg (fun z : ℍ => w • z)
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · change (w⁻¹ • path w s).re = 0
    rw [path, inv_smul_smul]
    rfl
  · change exp (interp (axis w (path w s)) d t) = exp (interp s d t)
    rw [axis_path]

theorem slide_axis {w : Frames} {s d : ℝ} {t : I} {z : ℍ}
    (he : slide w z d t = path w s) :
    z = path w (axis w z) ∧ interp (axis w z) d t = s := by
  have h := congrArg (fun y : ℍ => (w⁻¹ • y).re) he
  simp only [slide, path, inv_smul_smul] at h
  have hz : z = path w (axis w z) := by
    rw [path, ← inv_smul_eq_iff]
    exact UpperHalfPlane.ext_re_im h (exp_log (w⁻¹ • z).im_pos).symm
  refine ⟨hz, ?_⟩
  rw [hz, slide_path] at he
  exact (Isometry.of_dist_eq (path_isometry w)).injective he

private theorem compact_tube {T : Type*} [TopologicalSpace T] {D S : Set T}
    {e : ℝ} (f : T → ℝ → I → T) (hf : Continuous (fun p : (T × ℝ) × I => f p.1.1 p.1.2 p.2))
    (hs : IsCompact S) (hd : IsClosed D) (h : ∀ z ∈ S, ∀ t, f z e t ∉ D) :
    ∃ U : Set T, ∃ V : Set ℝ, IsOpen U ∧ IsOpen V ∧ S ⊆ U ∧ e ∈ V ∧
      ∀ z ∈ U, ∀ d ∈ V, ∀ t : I, f z d t ∉ D := by
  let g (p : (T × ℝ) × I) := f p.1.1 p.1.2 p.2
  have sub : (S ×ˢ ({e} : Set ℝ)) ×ˢ (univ : Set I) ⊆ g ⁻¹' Dᶜ := by
    rintro ⟨⟨z,d⟩,t⟩ h'
    have hd' : d = e := h'.1.2
    subst d
    exact h z h'.1.1 t
  obtain ⟨A,B,hA,_,ha,hb,h'⟩ := generalized_tube_lemma (hs.prod isCompact_singleton)
    isCompact_univ (hd.isOpen_compl.preimage hf) sub
  obtain ⟨U,V,hU,hV,hu,hv,h''⟩ := generalized_tube_lemma hs isCompact_singleton hA ha
  exact ⟨U,V,hU,hV,hu,hv rfl,fun z hz d hd' t => h' (show ((z,d),t) ∈ A ×ˢ B from
    ⟨h'' ⟨hz,hd'⟩, hb (mem_univ _)⟩)⟩

private theorem safe_tube (w : Frames) {b e : ℝ} (he : e ∈ Icc 0 b)
    {D : Set ℍ} (hd : IsClosed D) (hsep : Disjoint (slitSet w b) D) :
    ∃ U : Set ℍ, ∃ V : Set ℝ, IsOpen U ∧ IsOpen V ∧ slitSet w b ⊆ U ∧ e ∈ V ∧
      ∀ z ∈ U, ∀ d ∈ V, ∀ t : I, slide w z d t ∉ D := by
  refine compact_tube (e := e) (slide w) ?_ (compact_slit w b) hd ?_
  · exact continuous_slide w (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd
  rintro _ ⟨s,hs,rfl⟩ t
  rw [slide_path]
  obtain ⟨l,u⟩ := interp_bounds s e t
  have h : interp s e t ∈ Icc 0 b :=
    ⟨(le_min hs.1 he.1).trans l, u.trans (max_le hs.2 he.2)⟩
  exact disjoint_left.mp hsep (mem_image_of_mem (path w) h)

variable {A : Type*} [TopologicalSpace A] {w : Frames} {b : ℝ}

private theorem slide_choice {f : A → ℍ} (hf : Continuous f) (hb : 0 ≤ b)
    (hmiss : path w 0 ∉ range f ∨ path w b ∉ range f)
    {D : Set ℍ} (hd : IsClosed D) (hsep : Disjoint (slitSet w b) D) :
    ∃ d : ℝ, ∃ U : Set A, IsOpen U ∧ f ⁻¹' slitSet w b ⊆ U ∧
      ∀ a ∈ U, (∀ t, slide w (f a) d t ∉ D) ∧
        ((d < 0 ∧ axis w (f a) < b) ∨ (b < d ∧ 0 < axis w (f a))) := by
  have hc := (continuous_axis w).comp hf
  rcases hmiss with h | h
  · obtain ⟨U,V,hU,hV,hu,hv,hs⟩ := safe_tube w (right_mem_Icc.mpr hb) hd hsep
    have hh : b ∈ closure (Ioi b) := by rw [closure_Ioi]; exact self_mem_Ici
    obtain ⟨d,hd',hlt⟩ := mem_closure_iff_nhds.mp hh V (hV.mem_nhds hv)
    refine ⟨d, f ⁻¹' U ∩ {a | 0 < axis w (f a)}, (hU.preimage hf).inter
      (isOpen_lt continuous_const hc), ?_, fun _ ha => ⟨hs _ ha.1 _ hd', Or.inr ⟨hlt,ha.2⟩⟩⟩
    intro a ha
    refine ⟨hu ha, ?_⟩
    obtain ⟨s,hₛ,he⟩ := ha
    change 0 < axis w (f a)
    rw [← he, axis_path]
    exact hₛ.1.lt_of_ne (fun e => h ⟨a, e.symm ▸ he.symm⟩)
  · obtain ⟨U,V,hU,hV,hu,hv,hs⟩ := safe_tube w (left_mem_Icc.mpr hb) hd hsep
    have hh : (0 : ℝ) ∈ closure (Iio 0) := by rw [closure_Iio]; exact self_mem_Iic
    obtain ⟨d,hd',hlt⟩ := mem_closure_iff_nhds.mp hh V (hV.mem_nhds hv)
    refine ⟨d, f ⁻¹' U ∩ {a | axis w (f a) < b}, (hU.preimage hf).inter
      (isOpen_lt hc continuous_const), ?_, fun _ ha => ⟨hs _ ha.1 _ hd', Or.inl ⟨hlt,ha.2⟩⟩⟩
    intro a ha
    refine ⟨hu ha, ?_⟩
    obtain ⟨s,hₛ,he⟩ := ha
    change axis w (f a) < b
    rw [← he, axis_path]
    exact hₛ.2.lt_of_ne (fun e => h ⟨a, e ▸ he.symm⟩)

/-- Remove one entire slit without introducing new intersections with
a closed disjoint obstacle. Off the chosen tube the filling is fixed. -/
theorem slide_off [NormalSpace A] {f : A → ℍ} (hf : Continuous f) (hb : 0 ≤ b)
    (hmiss : path w 0 ∉ range f ∨ path w b ∉ range f)
    {D B : Set ℍ} (hd : IsClosed D) (hsep : Disjoint (slitSet w b) D)
    (hB : IsClosed B) (hsB : Disjoint (slitSet w b) B) :
    ∃ g : A → ℍ, Continuous g ∧ (∀ a, f a ∈ B → g a = f a) ∧
      (∀ a, g a ∉ slitSet w b) ∧ (∀ a, g a ∈ D → g a = f a) := by
  obtain ⟨d,U,hU,hu,hs⟩ := slide_choice hf hb hmiss hd hsep
  have disj : Disjoint (Uᶜ ∪ f ⁻¹' B) (f ⁻¹' slitSet w b) := by
    refine disjoint_left.mpr ?_
    rintro a ha hb'
    exact ha.elim (fun h => h (hu hb')) (fun h => disjoint_left.mp hsB hb' h)
  obtain ⟨φ,h0,h1,hφ⟩ := exists_continuous_zero_one_of_isClosed
    (hU.isClosed_compl.union (hB.preimage hf)) ((compact_slit w b).isClosed.preimage hf) disj
  let u : A → I := fun a => ⟨φ a, hφ a⟩
  have hu0 (a : A) (ha : a ∈ Uᶜ ∪ f ⁻¹' B) : u a = 0 := Subtype.ext (h0 ha)
  refine ⟨fun a => slide w (f a) d (u a),
    continuous_slide w hf continuous_const (φ.continuous.subtype_mk _), ?_, ?_, ?_⟩
  · intro a ha
    change slide w (f a) d (u a) = f a
    rw [hu0 a (Or.inr ha), slide_zero]
  · rintro a ⟨s,hs',he⟩
    change path w s = slide w (f a) d (u a) at he
    have ha : a ∈ U := by
      by_contra hn
      rw [hu0 a (Or.inl hn), slide_zero] at he
      exact hn (hu ⟨s,hs',he⟩)
    obtain ⟨hz,heq⟩ := slide_axis he.symm
    have hp : f a ∈ slitSet w b := by
      obtain ⟨hl,hr⟩ := interp_bounds (axis w (f a)) d (u a)
      refine ⟨axis w (f a), ?_, hz.symm⟩
      rw [heq] at hl hr
      rcases (hs a ha).2 with h | h
      · exact ⟨(le_max_iff.mp (hs'.1.trans hr)).resolve_right h.1.not_ge, h.2.le⟩
      · exact ⟨h.2.le, (min_le_iff.mp (hl.trans hs'.2)).resolve_right h.1.not_ge⟩
    have hφ1 : u a = 1 := Subtype.ext (h1 hp)
    rw [hφ1, interp] at heq
    simp at heq
    rcases (hs a ha).2 with h | h <;> linarith [hs'.1,hs'.2,h.1]
  · intro a ha
    have hn : a ∉ U := fun h => (hs a h).1 _ ha
    change slide w (f a) d (u a) = f a
    rw [hu0 a (Or.inl hn), slide_zero]

end EveryGenus37.Slit

