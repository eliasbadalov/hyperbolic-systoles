import EveryGenus37.BanksSew

/-!
Closed images of the compact cut donors upstairs in the sewing quotient.
Relative continuity on arbitrary sets can be checked on these two images.
-/

open Set Density
noncomputable section
namespace EveryGenus37.Slit
open Banks

private theorem continuous_of_two_closed {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {U V s : Set A} {f : A → B} (hU : IsClosed U) (hV : IsClosed V)
    (h : ∀ z, z ∈ U ∨ z ∈ V) (hl : ContinuousOn f (s ∩ U))
    (hr : ContinuousOn f (s ∩ V)) : ContinuousOn f s := by
  refine continuousOn_iff_isClosed.mpr fun t ht => ?_
  obtain ⟨u,hu,eu⟩ := continuousOn_iff_isClosed.mp hl t ht
  obtain ⟨v,hv,ev⟩ := continuousOn_iff_isClosed.mp hr t ht
  refine ⟨(u ∩ U) ∪ (v ∩ V),(hu.inter hU).union (hv.inter hV),?_⟩
  ext z
  constructor
  · rintro ⟨htz,hs⟩
    refine ⟨?_,hs⟩
    rcases h z with hz|hz
    · exact Or.inl ⟨((Set.ext_iff.mp eu z).mp ⟨htz,hs,hz⟩).1,hz⟩
    exact Or.inr ⟨((Set.ext_iff.mp ev z).mp ⟨htz,hs,hz⟩).1,hz⟩
  rintro ⟨⟨hz,ha⟩|⟨hz,hb⟩,hs⟩
  · exact ⟨((Set.ext_iff.mp eu z).mpr ⟨hz,hs,ha⟩).1,hs⟩
  exact ⟨((Set.ext_iff.mp ev z).mpr ⟨hz,hs,hb⟩).1,hs⟩

variable {p q : ℕ} {ι : Type} [Finite ι] {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} (hL : 0 < L)
    (ha : DisjointCuts (translates X a) L) (hb : DisjointCuts (translates Y b) L)

theorem closed_left : IsClosed (range (fromLeft hL ha hb)) := by
  let : Fact (0 < L) := ⟨hL⟩
  let := sewn_t2 hL ha hb
  have hd : Function.Surjective (down X a L) := fun z => Quotient.mk_surjective z
  change IsClosed (range ((sewing hL ha hb).inclL ∘ down X a L))
  rw [hd.range_comp]
  exact (isCompact_range (sewing hL ha hb).inclL.continuous).isClosed

theorem closed_right : IsClosed (range (fromRight hL ha hb)) := by
  let : Fact (0 < L) := ⟨hL⟩
  let := sewn_t2 hL ha hb
  have hd : Function.Surjective (down Y b L) := fun z => Quotient.mk_surjective z
  change IsClosed (range ((sewing hL ha hb).inclR ∘ down Y b L))
  rw [hd.range_comp]
  exact (isCompact_range (sewing hL ha hb).inclR.continuous).isClosed

theorem continuous_of_banks {s : Set (Sewn hL ha hb)} {f : Sewn hL ha hb → ℂ}
    (hl : ContinuousOn f (s ∩ range (fromLeft hL ha hb)))
    (hr : ContinuousOn f (s ∩ range (fromRight hL ha hb))) : ContinuousOn f s :=
  continuous_of_two_closed (closed_left hL ha hb) (closed_right hL ha hb)
    (sewn_cases hL ha hb) hl hr

end EveryGenus37.Slit
