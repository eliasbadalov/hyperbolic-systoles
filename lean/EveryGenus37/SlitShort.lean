import EveryGenus37.SlitContract
import EveryGenus37.SlitPerturb
import EveryGenus37.SlitBasepoint

/-!
A loop in the simultaneous cut space, including paths on banks and tips,
contracts relative to the basepoint whenever the projected diameter is
strictly below L/2. The length form follows from the two arcs of a loop.
-/

open Set
open scoped UpperHalfPlane unitInterval ENNReal

namespace EveryGenus37.Slit

variable {ι : Type*} {W : ι → Frames} {L : ℝ}

private theorem push_finite (hL : 0 < L) (sep : Spaced W L)
    {T : Set ι} (hT : T.Finite) (c : C(I, Many W L)) (hc : ClosedLoop c)
    (hn : Narrow c) (hit : ∀ a i, (c a).val.1 ∈ slitSet (W i) (L/2) → i ∈ T) :
    ∃ d : C(I, Many W L), c.HomotopicWith d ClosedLoop ∧ ClosedLoop d ∧ Narrow d ∧
      ∀ a, (d a).val.1 ∉ cuts W L := by
  induction T, hT using Set.Finite.induction_on generalizing c with
  | empty =>
    refine ⟨c,ContinuousMap.HomotopicWith.refl c hc,hc,hn,?_⟩
    intro a ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact hit a i hi
  | @insert i T _ _ ih =>
    obtain ⟨d,hcd,hd,hnd,hoff,hrest⟩ := push_loop hL sep i c hc hn
    have hit' (a : I) (j : ι) (ha : (d a).val.1 ∈ slitSet (W j) (L/2)) : j ∈ T := by
      have hj : j ≠ i := fun e => hoff a (e ▸ ha)
      have he := hrest a (mem_iUnion.mpr ⟨⟨j,hj⟩,ha⟩)
      exact (mem_insert_iff.mp (hit a j (he ▸ ha))).resolve_left hj
    obtain ⟨e,hde,he,hne,hclear⟩ := ih d hd hnd hit'
    exact ⟨e,hcd.trans hde,he,hne,hclear⟩

private theorem based_to_free {E : Type*} [TopologicalSpace E] {c d : C(I,E)}
    (hc : ClosedLoop c) (h : c.HomotopicRel d {0,1}) : c.HomotopicWith d ClosedLoop := by
  obtain ⟨H⟩ := h
  refine ⟨{ toHomotopy := H.toHomotopy, prop' := ?_ }⟩
  intro t
  change H (t,0) = H (t,1)
  rw [H.eq_fst t (show (0 : I) ∈ ({0,1} : Set I) from Or.inl rfl),
    H.eq_fst t (show (1 : I) ∈ ({0,1} : Set I) from Or.inr rfl)]
  exact hc

theorem narrow_contracts (hL : 0 < L) (sep : Spaced W L)
    (c : C(I, Many W L)) (hc : ClosedLoop c) (hn : Narrow c) :
    c.HomotopicRel (ContinuousMap.const I (c 0)) {0,1} := by
  have hz : Continuous (fun t => (c t).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp c.continuous)
  have hf := (cuts_locally_finite W L hL sep).finite_nonempty_inter_compact (isCompact_range hz)
  obtain ⟨d,hcd,hd,hnd,hclear⟩ := push_finite hL sep hf c hc hn (fun a _ ha => ⟨_,ha,a,rfl⟩)
  have hnull := contract_narrow hL sep d (congrArg (fun x : Many W L => x.val.1) hd) hnd hclear
  exact free_to_based (hcd.trans (based_to_free hd hnull))

theorem short_contracts (hL : 0 < L) (sep : Spaced W L)
    (c : C(I, Many W L)) (hc : c 0 = c 1)
    (hlen : eVariationOn (fun t => (c t).val.1) univ < ENNReal.ofReal L) :
    c.HomotopicRel (ContinuousMap.const I (c 0)) {0,1} :=
  narrow_contracts hL sep c hc (loop_diameter (fun t => (c t).val.1)
    (congrArg (fun x : Many W L => x.val.1) hc) hlen)

end EveryGenus37.Slit

