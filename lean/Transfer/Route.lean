import Transfer.Arc

open Set
namespace Transfer

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

/-- A seam in the native universal cover. The map F lifts the map to
the original component that contracts the puncture circle to its center.
The gap hypothesis only concerns arcs avoiding the seam in their interior. -/
structure SeamEstimates (S : Set M) (F : M → N) (L R : ℝ) : Prop where
  closed : IsClosed S
  constant : ∀ {c : ℝ → M} {a b}, Arc c a b → MapsTo c (Icc a b) S → F (c a) = F (c b)
  returnCost : ∀ {c : ℝ → M} {a b}, Arc c a b → c a ∈ S → c b ∈ S →
    ¬ MapsTo c (Icc a b) S → L/2 ≤ b-a
  gap : ∀ {c : ℝ → M} {a b}, Arc c a b → MapsTo c (Ioo a b) Sᶜ →
    c a ∈ S → c b ∈ S →
    F (c a) ≠ F (c b) ∧ dist (F (c a)) (F (c b)) ≤ b-a+4*R

variable {S : Set M} {F : M → N} {L R : ℝ}

theorem SeamEstimates.one_return (e : SeamEstimates S F L R)
    {c : ℝ → M} {a b : ℝ} (h : Arc c a b) (ha : c a ∈ S) (hb : c b ∈ S)
    (hout : ¬ MapsTo c (Icc a b) S) (hs : b-a < L) :
    F (c a) ≠ F (c b) ∧ dist (F (c a)) (F (c b)) ≤ b-a+4*R := by
  obtain ⟨u,v,hau,huv,hvb,hu,hv,hgap⟩ := h.interval e.closed ha hb hout
  have hi := h.restrict hau huv hvb
  have hp := e.returnCost hi hu hv (by
    intro hall
    have hm : (u+v)/2 ∈ Ioo u v := ⟨by linarith,by linarith⟩
    exact hgap hm (hall (Ioo_subset_Icc_self hm)))
  have side {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y)
      (hsmall : y-x < L/2) (hsx : c x ∈ S) (hsy : c y ∈ S) : F (c x) = F (c y) := by
    rcases hxy.eq_or_lt with h'|h'
    · rw [h']
    have harc := h.restrict hx h' hy
    exact e.constant harc (Classical.byContradiction fun hn => hsmall.not_ge (e.returnCost harc hsx hsy hn))
  rw [side le_rfl (huv.le.trans hvb) hau (by linarith) ha hu,
    ← side (hau.trans huv.le) le_rfl hvb (by linarith) hv hb]
  obtain ⟨hne,hbound⟩ := e.gap hi hgap hu hv
  exact ⟨hne,by linarith⟩

end Transfer
