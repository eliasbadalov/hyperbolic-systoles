import Transfer.Segment

open SystolicGrowth.Sewn Set
open scoped UpperHalfPlane
namespace Transfer

variable {h g : ℕ} {X : ClosedHyperbolicSurface h} {C : ℝ}
    {P : Twins X C g} {o : ℍ} {M : Type*} [MetricSpace M]

/-- The preimage of the single seam, written using the concrete pairs
generating the quotient. -/
def seam (P : Twins X C g) : Set P.GluedCarrier :=
  ⋃ k : Fin (2-1), range (P.gluedMk ∘ P.seamSource k)

theorem Pinch.compare (D : Pinch P o) (mid : Midpoint)
    (hs : 4 * gluingRadius C g < X.systole)
    (π : M → P.GluedCarrier) (F : M → ℍ) (hf : Continuous F)
    (he : ∀ y, project X (F y) = D.map (π y))
    {c : ℝ → M} {a b : ℝ} (h : Arc c a b)
    (i : Fin 2) (δ : Icc a b → P.ChainComponent i)
    (hδ : Continuous δ) (hi : ∀ t : Icc a b, π (c t) = P.gluedMk ⟨i,δ t⟩)
    (localSpeed : UnitLocal (fun t => (δ t).val))
    (inj : Function.Injective (fun x : P.ChainComponent i => P.gluedMk ⟨i,x⟩)) :
    ∃ d : Chord X (F (c a)) (F (c b)) (b-a) (gluingRadius C g),
      π (c a) = π (c b) → project X d.p = project X d.q := by
  let v (t : Icc a b) := F (c t)
  have hv : Continuous v := hf.comp (continuousOn_iff_continuous_domRestrict.mp h.cont)
  have hn (t : Icc a b) : dist (project X (v t)) (δ t).val ≤ 2 * gluingRadius C g := by
    unfold v
    rw [he,hi]
    exact D.close ⟨i,δ t⟩
  obtain ⟨d,hp,hq⟩ := chord_of_segment mid X h.pos P.radius_pos hs _
    (continuous_subtype_val.comp hδ) localSpeed v hv hn
  refine ⟨d,fun hsame => hp.trans ((congrArg Subtype.val (inj ?_)).trans hq.symm)⟩
  exact (hi ⟨a,le_rfl,h.pos.le⟩).symm.trans (hsame.trans (hi ⟨b,h.pos.le,le_rfl⟩))

theorem Pinch.seam_constant (D : Pinch P o) (y : P.GluedCarrier) (hy : y ∈ Transfer.seam P) :
    D.map y = project X o := by
  obtain ⟨k,z,rfl⟩ := mem_iUnion.mp hy
  exact D.seam k z

end Transfer
