import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.SigmaCompact

open Set
namespace EveryGenus37

/-- Saturating a point by successive finite unions of compact
neighborhoods exhausts a connected paracompact manifold. -/
theorem connected_sigma {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [ParacompactSpace X] [LocallyCompactSpace X] (x : X) : SigmaCompactSpace X := by
  choose K hk hn using (fun x : X => exists_compact_mem_nhds x)
  obtain ⟨U,ho,hU,lf,hs⟩ := precise_refinement (fun i => interior (K i))
    (fun _ => isOpen_interior)
    (iUnion_eq_univ_iff.mpr (fun i => ⟨i,mem_interior_iff_mem_nhds.mpr (hn i)⟩))
  let step (s : Set X) := ⋃ i ∈ {j | (U j ∩ s).Nonempty}, K i
  let C : ℕ → Set X := Nat.rec {x} (fun _ s => step s)
  have hc (n : ℕ) : IsCompact (C n) := by
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih => exact (lf.finite_nonempty_inter_compact ih).isCompact_biUnion (fun i _ => hk i)
  let V := ⋃ n, C n
  have sat (i : X) (h : (U i ∩ V).Nonempty) : U i ⊆ V := by
    obtain ⟨a,ha,hv⟩ := h
    obtain ⟨n,hc⟩ := mem_iUnion.mp hv
    intro b hb
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    exact mem_iUnion₂.mpr ⟨i,⟨a,ha,hc⟩,interior_subset (hs i hb)⟩
  have hcl : IsClopen V := by
    constructor
    swap
    · apply isOpen_iff_mem_nhds.mpr
      intro y hy
      obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp hU y
      exact Filter.mem_of_superset ((ho i).mem_nhds hi) (sat i ⟨y,hi,hy⟩)
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp hU y
      exact Filter.mem_of_superset ((ho i).mem_nhds hi)
        (fun z hz hv => hy (sat i ⟨z,hz,hv⟩ hi))
  exact ⟨C,hc,hcl.eq_univ ⟨x,mem_iUnion.mpr ⟨0,mem_singleton x⟩⟩⟩

end EveryGenus37
