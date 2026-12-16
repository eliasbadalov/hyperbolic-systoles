import EveryGenus37.BanksSew
import EveryGenus37.BanksHalf

/-! A clopen set on the simultaneous cut is saturated over the
uncut upper half-plane because each doubled bank is connected. -/

open Set Density
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks
open Slit

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ}

theorem on_cut [DecidableEq ι] {W : ι → Frames} (hL : 0 < L) (hd : DisjointCuts W L)
    (x : Many W L) (h : x.val.1 ∈ cuts W L) :
    ∃ i s, x = boundaryMany hL hd i s := by
  obtain ⟨i,t,ht,he⟩ := mem_iUnion.mp h
  have hv := x.property i
  simp only [Cut,mem_ofPred_eq,← he,param_on_line _ hL,min_eq_right ht.2,max_eq_right ht.1] at hv
  rcases hv with h|h
  · exact ⟨i,signed L true t,eq_boundary hL hd _ _ _ (by rw [signed_norm hL _ ht,he]) h.2⟩
  · exact ⟨i,signed L false t,eq_boundary hL hd _ _ _ (by rw [signed_norm hL _ ht,he]) h.2⟩

theorem on_cut_iff [DecidableEq ι] {W : ι → Frames} (hL : 0 < L) (hd : DisjointCuts W L)
    (x : Many W L) : x.val.1 ∈ cuts W L ↔ ∃ i s, x = boundaryMany hL hd i s := by
  refine ⟨on_cut hL hd x,?_⟩
  rintro ⟨i,s,rfl⟩
  have hs : ‖s‖ ∈ Icc 0 (L/2) := ⟨norm_nonneg _,by
    simpa only [abs_of_pos hL] using AddCircle.norm_le_half_period L (x := s) hL.ne'⟩
  exact mem_iUnion.mpr ⟨i,‖s‖,hs,rfl⟩

theorem left_on_cut (hL : 0 < L) (ha : DisjointCuts (translates X a) L)
    (hb : DisjointCuts (translates Y b) L) (x : Sheet X a L) :
    x.val.1 ∈ cuts (translates X a) L ↔ fromLeft hL ha hb x ∈ range (fromRight hL ha hb) := by
  rw [on_cut_iff hL ha]
  constructor
  · rintro ⟨⟨i,γ⟩,s,rfl⟩
    exact ⟨_,(right_bank hL ha hb i 1 s).trans (left_bank hL ha hb i γ s).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨i,u,γ,δ,hx,_⟩ := (opposite_eq hL ha hb x y).mp hy.symm
    exact ⟨_,_,hx⟩

theorem right_on_cut (hL : 0 < L) (ha : DisjointCuts (translates X a) L)
    (hb : DisjointCuts (translates Y b) L) (y : Sheet Y b L) :
    y.val.1 ∈ cuts (translates Y b) L ↔ fromRight hL ha hb y ∈ range (fromLeft hL ha hb) := by
  rw [on_cut_iff hL hb]
  constructor
  · rintro ⟨⟨i,δ⟩,s,rfl⟩
    have h := right_bank hL ha hb i δ (-s)
    rw [neg_neg] at h
    exact ⟨_,(left_bank hL ha hb i 1 (-s)).trans h.symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨i,u,γ,δ,_,hy⟩ := (opposite_eq hL ha hb x y).mp hx
    exact ⟨_,_,hy⟩

theorem sheet_connected (hL : 0 < L) (ha : DisjointCuts (translates X a) L) :
    ConnectedSpace (Sheet X a L) := by
  let : Fact (0 < L) := ⟨hL⟩
  let W := translates X a
  let f : Sheet X a L → ℍ := fun x => x.val.1
  have hc : IsClosedMap f :=
    isClosedMap_fst_of_compactSpace.comp (many_closed L W).isClosedEmbedding_subtypeVal.isClosedMap
  have hs : Function.Surjective f := fun z => ⟨canonicalLift W L z,rfl⟩
  have hp : PreconnectedSpace (Sheet X a L) := by
    apply preconnectedSpace_iff_clopen.mpr
    intro S hS
    have sat (x y : Sheet X a L) (he : f x = f y) (hx : x ∈ S) : y ∈ S := by
      change x.val.1 = y.val.1 at he
      by_cases h : x.val.1 ∈ cuts W L
      · obtain ⟨i,u,rfl⟩ := on_cut hL ha x h
        obtain ⟨j,v,rfl⟩ := on_cut hL ha y (he ▸ h)
        have hq (s : AddCircle L) : ‖s‖ ∈ Icc 0 (L/2) := ⟨norm_nonneg _,by
          simpa only [abs_of_pos hL] using AddCircle.norm_le_half_period L (x := s) hL.ne'⟩
        have hij : i = j := by
          by_contra hn
          exact ha i j hn _ (hq u) _ (hq v) he
        subst j
        have ho := hS.preimage (boundaryMany hL ha i).continuous
        have hall := (isClopen_iff.mp ho).resolve_left (Set.Nonempty.ne_empty ⟨u,hx⟩)
        exact show v ∈ boundaryMany hL ha i ⁻¹' S from hall.symm ▸ mem_univ v
      · have hy : y.val.1 ∉ cuts W L := he ▸ h
        have hxy := canonical_lift_of_away hL x h
        rw [he,canonical_lift_of_away hL y hy] at hxy
        exact hxy.symm ▸ hx
    have he : (f '' S)ᶜ = f '' Sᶜ := by
      ext z
      obtain ⟨x,rfl⟩ := hs z
      constructor
      · intro h
        exact ⟨x,fun h' => h (mem_image_of_mem _ h'),rfl⟩
      · rintro ⟨y,hy,hey⟩ ⟨w,hw,hew⟩
        exact hy (sat w y (hew.trans hey.symm) hw)
    have ho : IsClopen (f '' S) := ⟨hc _ hS.isClosed,
      isClosed_compl_iff.mp (by rw [he]; exact hc _ hS.compl.isClosed)⟩
    rcases isClopen_iff.mp ho with h|h
    · exact Or.inl (image_eq_empty.mp h)
    · refine Or.inr (eq_univ_of_forall fun y => ?_)
      obtain ⟨x,hx,he'⟩ := show f y ∈ f '' S from h.symm ▸ mem_univ _
      exact sat x y he' hx
  exact { toPreconnectedSpace := hp, toNonempty := ⟨canonicalLift W L UpperHalfPlane.I⟩ }

theorem sewn_connected [Nonempty ι] (hL : 0 < L)
    (ha : DisjointCuts (translates X a) L) (hb : DisjointCuts (translates Y b) L) :
    ConnectedSpace (Sewn hL ha hb) := by
  let : ConnectedSpace (Sheet X a L) := sheet_connected hL ha
  let : ConnectedSpace (Sheet Y b L) := sheet_connected hL hb
  have hh : range (fromLeft hL ha hb) ∪ range (fromRight hL ha hb) = univ :=
    eq_univ_of_forall (sewn_cases hL ha hb)
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [connectedSpace_iff_univ,← hh]
  exact IsConnected.union ⟨seam hL ha hb i 0,⟨_,left_bank hL ha hb i 1 0⟩,
    ⟨_,right_bank hL ha hb i 1 0⟩⟩ (isConnected_range (fromLeft hL ha hb).continuous)
    (isConnected_range (fromRight hL ha hb).continuous)

end EveryGenus37.Banks
