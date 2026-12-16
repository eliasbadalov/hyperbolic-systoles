import EveryGenus37.SlitEscape
import EveryGenus37.SlitSlide
import EveryGenus37.SlitCone
import Mathlib.Topology.Compactness.LocallyFinite

/-!
An unrestricted compact filling that misses at least one endpoint per
slit can be modified away from all slits, relative to its prescribed
boundary. The process is finite by local finiteness. Each slide avoids
introducing *any* new intersection with another slit, in particular a
previously omitted tip remains omitted.
-/

open Set
open scoped UpperHalfPlane unitInterval ENNReal

namespace EveryGenus37.Slit

variable {ι : Type*} {W : ι → Frames} {L : ℝ}

def Spaced (W : ι → Frames) (L : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ s ∈ Icc 0 (L/2), ∀ t ∈ Icc 0 (L/2),
      L/4 ≤ dist (path (W i) s) (path (W j) t)

def others (W : ι → Frames) (L : ℝ) (i : ι) :=
  cuts (fun j : {j // j ≠ i} => W j) L

theorem others_closed (hL : 0 < L) (sep : Spaced W L) (i : ι) :
    IsClosed (others W L i) :=
  cuts_closed _ _ hL fun _ _ hjk => sep _ _ (fun h => hjk (Subtype.ext h))

theorem others_disjoint (hL : 0 < L) (sep : Spaced W L) (i : ι) :
    Disjoint (slitSet (W i) (L/2)) (others W L i) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨s,hs,rfl⟩ hx
  obtain ⟨j,t,ht,he⟩ := mem_iUnion.mp hx
  have h := sep j.val i j.property t ht s hs
  change path (W j.val) t = path (W i) s at he
  rw [he, dist_self] at h
  linarith

private theorem remove_finite {A : Type*} [TopologicalSpace A] [NormalSpace A]
    (hL : 0 < L) (sep : Spaced W L)
    {B : Set ℍ} (hc : IsClosed B) (hb : Disjoint (cuts W L) B)
    {T : Set ι} (hT : T.Finite)
    {f : A → ℍ} (hf : Continuous f)
    (hmiss : ∀ i, path (W i) 0 ∉ range f ∨ path (W i) (L/2) ∉ range f)
    (hit : ∀ a i, f a ∈ slitSet (W i) (L/2) → i ∈ T) :
    ∃ g : A → ℍ, Continuous g ∧ (∀ a, f a ∈ B → g a = f a) ∧
      ∀ a, g a ∉ cuts W L := by
  induction T, hT using Set.Finite.induction_on generalizing f with
  | empty =>
    refine ⟨f,hf,fun _ _ => rfl,?_⟩
    intro a ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact hit a i hi
  | @insert i T _ _ ih =>
    have hd : Disjoint (slitSet (W i) (L/2)) B :=
      Disjoint.mono_left (subset_iUnion (fun j => path (W j) '' Icc 0 (L/2)) i) hb
    obtain ⟨g,hg,hfix,hoff,hrest⟩ := slide_off hf (half_pos hL).le (hmiss i)
      (others_closed hL sep i) (others_disjoint hL sep i) hc hd
    have preserve (a : A) (j : ι) (ha : g a ∈ slitSet (W j) (L/2)) :
        j ≠ i ∧ g a = f a := by
      have hj : j ≠ i := fun e => hoff a (e ▸ ha)
      exact ⟨hj,hrest a (mem_iUnion.mpr ⟨⟨j,hj⟩,ha⟩)⟩
    have miss (j : ι) : path (W j) 0 ∉ range g ∨ path (W j) (L/2) ∉ range g := by
      have nohit (s : ℝ) (hs : s ∈ Icc 0 (L/2)) (hm : path (W j) s ∉ range f) :
          path (W j) s ∉ range g := by
        rintro ⟨a,ha⟩
        exact hm ⟨a, (preserve a j ⟨s,hs,ha.symm⟩).2.symm.trans ha⟩
      exact (hmiss j).imp (nohit _ (left_mem_Icc.mpr (half_pos hL).le))
        (nohit _ (right_mem_Icc.mpr (half_pos hL).le))
    have hit' (a : A) (j : ι) (ha : g a ∈ slitSet (W j) (L/2)) : j ∈ T := by
      obtain ⟨hne,he⟩ := preserve a j ha
      exact (mem_insert_iff.mp (hit a j (he ▸ ha))).resolve_left hne
    obtain ⟨h,hh,hfixed,hsafe⟩ := ih hg miss hit'
    exact ⟨h,hh,fun a ha => (hfixed a ((hfix a ha).symm ▸ ha)).trans (hfix a ha),hsafe⟩

/-- Contraction in the complement of all slits. There is no simplicity
assumption on the loop, and the entire original basepoint stays fixed. -/
theorem fill_narrow (hL : 0 < L) (sep : Spaced W L)
    {z : I → ℍ} (hc : Continuous z) (hz : z 0 = z 1)
    (hdist : ∀ s t, dist (z s) (z t) < L / 2) (homit : ∀ u, z u ∉ cuts W L) :
    ∃ H : I × I → ℍ, Continuous H ∧ (∀ t, H (0,t) = z t) ∧
      (∀ t, H (1,t) = z 0) ∧ (∀ t, H (t,0) = z 0) ∧ (∀ t, H (t,1) = z 0) ∧
      ∀ a, H a ∉ cuts W L := by
  have hcone := cone_continuous hc
  have hfinite := (cuts_locally_finite W L hL sep).finite_nonempty_inter_compact
    (isCompact_range hcone)
  have hmiss (i : ι) :
      path (W i) 0 ∉ range (cone z) ∨ path (W i) (L/2) ∉ range (cone z) := by
    by_contra! h
    obtain ⟨⟨a,ha⟩,b,hb⟩ := h
    have hd := cone_diameter hdist b a
    rw [ha,hb,path_isometry,Real.dist_eq,sub_zero,abs_of_pos (half_pos hL)] at hd
    exact lt_irrefl _ hd
  have hd : Disjoint (cuts W L) (range z) := by
    refine disjoint_left.mpr ?_
    rintro _ h ⟨u,rfl⟩
    exact homit u h
  obtain ⟨H,hH,hfix,hsafe⟩ := remove_finite hL sep (isCompact_range hc).isClosed hd
    hfinite hcone hmiss (fun a _ ha => ⟨_,ha,a,rfl⟩)
  have fixed (a : I × I) (t : I) (he : cone z a = z t) : H a = z t :=
    (hfix a ⟨t,he.symm⟩).trans he
  refine ⟨H,hH,fun t => fixed _ _ (segment_zero _ _),fun t => fixed _ _ (segment_one _ _),
    fun t => fixed _ _ (segment_refl _ _),?_,hsafe⟩
  intro t
  apply fixed
  change segment (z 1) (z 0) t = z 0
  rw [← hz,segment_refl]

theorem fill_short (hL : 0 < L) (sep : Spaced W L)
    {z : I → ℍ} (hc : Continuous z) (hz : z 0 = z 1)
    (hlen : eVariationOn z univ < ENNReal.ofReal L) (homit : ∀ u, z u ∉ cuts W L) :
    ∃ H : I × I → ℍ, Continuous H ∧ (∀ t, H (0,t) = z t) ∧
      (∀ t, H (1,t) = z 0) ∧ (∀ t, H (t,0) = z 0) ∧ (∀ t, H (t,1) = z 0) ∧
      ∀ a, H a ∉ cuts W L :=
  fill_narrow hL sep hc hz (loop_diameter z hz hlen) homit

end EveryGenus37.Slit

