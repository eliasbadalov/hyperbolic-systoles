import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! Gluing two spaces on a family of disjoint embedded banks.
The displayed relation is already transitive, so no further points
are identified. Compact bank families give a closed equivalence relation. -/

open Set Topology
namespace EveryGenus37.Banks

private theorem hausdorff_quotient {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [CompactSpace A] {π : A → B} (hq : IsQuotientMap π)
    (hr : IsClosed {z : A × A | π z.1 = π z.2}) : T2Space B := by
  have hclosed : IsClosedMap π := by
    intro U hU
    apply hq.isCoinducing.isClosed_preimage.mp
    have he : π ⁻¹' (π '' U) =
        Prod.snd '' ({z : A × A | π z.1 = π z.2} ∩ Prod.fst ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨y,hy,e⟩
        exact ⟨(y,x),⟨e,hy⟩,rfl⟩
      · rintro ⟨⟨y,z⟩,⟨e,hy⟩,rfl⟩
        exact ⟨y,hy,e⟩
    rw [he]
    exact ((hr.inter (hU.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  have hp : IsProperMap π := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous,hclosed,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact (hr.preimage (continuous_id.prodMk (continuous_const (y := x)))).isCompact
  rw [t2_iff_isClosed_diagonal]
  have he : diagonal B = Prod.map π π '' diagonal A := by
    ext z
    rcases z with ⟨x,y⟩
    constructor
    · change x = y → _
      rintro rfl
      obtain ⟨u,rfl⟩ := hq.surjective x
      exact ⟨(u,u), rfl, rfl⟩
    · rintro ⟨⟨u,v⟩,h,h'⟩
      change u = v at h
      subst v
      exact (congrArg Prod.fst h').symm.trans (congrArg Prod.snd h')
  rw [he]
  exact (hp.prodMap hp).isClosedMap _ isClosed_diagonal

/-- The data are exactly the two injections and the paths to be matched. -/
structure Pairing (ι C A B : Type) [TopologicalSpace C] [TopologicalSpace A]
    [TopologicalSpace B] where
  left : ι → ContinuousMap C A
  right : ι → ContinuousMap C B
  left_inj : ∀ {i j x y}, left i x = left j y → i = j ∧ x = y
  right_inj : ∀ {i j x y}, right i x = right j y → i = j ∧ x = y

namespace Pairing

variable {ι C A B : Type} [TopologicalSpace C] [TopologicalSpace A] [TopologicalSpace B]
    (P : Pairing ι C A B)

def rel (x y : A ⊕ B) : Prop :=
  x = y ∨
  (∃ i u, x = .inl (P.left i u) ∧ y = .inr (P.right i u)) ∨
   ∃ i u, x = .inr (P.right i u) ∧ y = .inl (P.left i u)

def glue : Setoid (A ⊕ B) where
  r := P.rel
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h|⟨i,u,h,k⟩|⟨i,u,h,k⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨i,u,k,h⟩)
      · exact Or.inr (Or.inl ⟨i,u,k,h⟩)
    intro x y z h k
    rcases h with h|⟨i,u,rfl,rfl⟩|⟨i,u,rfl,rfl⟩
    · subst y
      exact k
    · rcases k with rfl|⟨j,v,hj,rfl⟩|⟨j,v,hj,rfl⟩
      · exact Or.inr (Or.inl ⟨i,u,rfl,rfl⟩)
      · cases hj
      · obtain ⟨rfl,rfl⟩ := P.right_inj (Sum.inr.inj hj)
        exact Or.inl rfl
    · rcases k with rfl|⟨j,v,hj,rfl⟩|⟨j,v,hj,rfl⟩
      · exact Or.inr (Or.inr ⟨i,u,rfl,rfl⟩)
      · obtain ⟨rfl,rfl⟩ := P.left_inj (Sum.inl.inj hj)
        exact Or.inl rfl
      · cases hj

abbrev Joined := Quotient P.glue

def inclL : ContinuousMap A P.Joined :=
  ⟨fun x => Quotient.mk P.glue (.inl x), continuous_quotient_mk'.comp continuous_inl⟩

def inclR : ContinuousMap B P.Joined :=
  ⟨fun x => Quotient.mk P.glue (.inr x), continuous_quotient_mk'.comp continuous_inr⟩

theorem inclL_injective : Function.Injective P.inclL := by
  intro x y h
  have he : P.rel (.inl x) (.inl y) := Quotient.exact h
  simpa [rel] using he

theorem inclR_injective : Function.Injective P.inclR := by
  intro x y h
  have he : P.rel (.inr x) (.inr y) := Quotient.exact h
  simpa [rel] using he

theorem overlap {x : A} {y : B} :
    P.inclL x = P.inclR y ↔ ∃ i u, x = P.left i u ∧ y = P.right i u := by
  change Quotient.mk P.glue _ = Quotient.mk P.glue _ ↔ _
  rw [Quotient.eq]
  change P.rel (.inl x) (.inr y) ↔ _
  simp [rel]

theorem seam (i : ι) (u : C) : P.inclL (P.left i u) = P.inclR (P.right i u) :=
  P.overlap.mpr ⟨i,u,rfl,rfl⟩

theorem cases (z : P.Joined) : (∃ x, P.inclL x = z) ∨ ∃ y, P.inclR y = z := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
  cases x with
  | inl a => exact Or.inl ⟨a,rfl⟩
  | inr b => exact Or.inr ⟨b,rfl⟩

variable [Finite ι] [CompactSpace C] [T2Space A] [T2Space B]

theorem rel_closed : IsClosed {z : (A ⊕ B) × (A ⊕ B) | P.rel z.1 z.2} := by
  let f (i : ι) (u : C) : (A ⊕ B) × (A ⊕ B) := (.inl (P.left i u), .inr (P.right i u))
  have hf (i : ι) : Continuous (f i) :=
    (continuous_inl.comp (P.left i).continuous).prodMk
      (continuous_inr.comp (P.right i).continuous)
  have he : {z : (A ⊕ B) × (A ⊕ B) | P.rel z.1 z.2} =
      diagonal _ ∪ ((⋃ i, range (f i)) ∪ (⋃ i, range (Prod.swap ∘ f i))) := by
    ext z
    rcases z with ⟨x,y⟩
    simp only [mem_ofPred_eq, rel, mem_union, mem_diagonal_iff, mem_iUnion, mem_range,
      Function.comp_apply, f, Prod.swap_prod_mk, Prod.mk.injEq]
    simp only [eq_comm]
  rw [he]
  exact isClosed_diagonal.union ((isClosed_iUnion_of_finite (fun i =>
    (isCompact_range (hf i)).isClosed)).union (isClosed_iUnion_of_finite (fun i =>
      (isCompact_range (continuous_swap.comp (hf i))).isClosed)))

instance [CompactSpace A] [CompactSpace B] : T2Space P.Joined :=
  hausdorff_quotient (π := Quotient.mk P.glue) isQuotientMap_quotient_mk'
    (by simp only [Quotient.eq]; exact P.rel_closed)

end Pairing
end EveryGenus37.Banks
