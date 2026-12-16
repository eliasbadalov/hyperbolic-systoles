import Transfer.Chord

open Set SystolicGrowth.Sewn
open scoped UpperHalfPlane
namespace Transfer

variable {M : Type*} [MetricSpace M] {h : ℕ} {X : ClosedHyperbolicSurface h}
    {S : Set M} {F : M → ℍ} {r L : ℝ}

theorem constant_on_arc (hc : IsCoveringMap (project X)) (hf : Continuous F)
    {o : ℍ} (hS : ∀ y ∈ S, project X (F y) = project X o)
    {c : ℝ → M} {a b : ℝ} (h : Arc c a b) (hs : MapsTo c (Icc a b) S) :
    F (c a) = F (c b) := by
  let s : Icc a b := ⟨a,le_rfl,h.pos.le⟩
  let t : Icc a b := ⟨b,h.pos.le,le_rfl⟩
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have he : (fun _ : Icc a b => F (c a)) = fun u : Icc a b => F (c u) := by
    apply hc.eq_of_comp_eq continuous_const
      (hf.comp (continuousOn_iff_continuous_domRestrict.mp h.cont)) _ s rfl
    funext u
    exact (hS _ (hs s.property)).trans (hS _ (hs u.property)).symm
  exact congrFun he t

/-- Compare a short displacement of a deck transformation to that of
its image, including in the kernel case. -/
theorem short_deck (hc : IsCoveringMap (project X)) (hf : Continuous F)
    (small : 4*r < X.systole) (room : 4*r < L/2)
    (arcs : ∀ x y : M, x ≠ y → ∃ c, Arc c 0 (dist x y) ∧ c 0 = x ∧ c (dist x y) = y)
    (closed : IsClosed S) {o : ℍ} (pin : ∀ y ∈ S, project X (F y) = project X o)
    (cost : ∀ {c : ℝ → M} {a b}, Arc c a b → c a ∈ S → c b ∈ S →
      ¬ MapsTo c (Icc a b) S → L/2 ≤ b-a)
    (τ : M → M) (hτ : Isometry τ) (free : ∀ x, τ x ≠ x) (stable : MapsTo τ S S)
    (wind : ∀ {c : ℝ → M} {a b}, Arc c a b → τ (c a) = c b → MapsTo c (Icc a b) S → L ≤ b-a)
    (chords : ∀ {c : ℝ → M} {a b}, Arc c a b → MapsTo c (Ioo a b) Sᶜ →
      ∃ d : Chord X (F (c a)) (F (c b)) (b-a) r, τ (c a) = c b → project X d.p = project X d.q)
    (u : X.deckGroup) (hu : ∀ y, F (τ y) = u • F y)
    (x : M) (hs : dist x (τ x) < L) :
    u ≠ 1 ∧ ∃ w : ℍ, dist w (u • w) ≤ dist x (τ x) + 4*r := by
  have se : SeamEstimates S F L r := by
    refine ⟨closed,constant_on_arc hc hf pin,cost,?_⟩
    intro c a b h hg ha hb
    obtain ⟨d,_⟩ := chords h hg
    have hn : ¬ MapsTo c (Icc a b) S := by
      intro hall
      have hm : (a+b)/2 ∈ Ioo a b := ⟨by linarith [h.pos],by linarith [h.pos]⟩
      exact hg hm (hall (Ioo_subset_Icc_self hm))
    exact ⟨d.returning (room.trans_le (cost h ha hb hn)),d.cost⟩
  have plain {c : ℝ → M} {a b} (h : Arc c a b) (ht : τ (c a) = c b)
      (hg : MapsTo c (Icc a b) Sᶜ) :
      F (c a) ≠ F (c b) ∧ dist (F (c a)) (F (c b)) ≤ b-a+4*r := by
    obtain ⟨d,he⟩ := chords h (fun _ hx => hg (Ioo_subset_Icc_self hx))
    exact ⟨d.closed (sub_pos.mpr h.pos) small (he ht),d.cost⟩
  obtain ⟨y,hne,hbound⟩ := se.short arcs τ hτ free stable wind plain x hs
  rw [hu] at hne hbound
  exact ⟨fun h => hne (by rw [h,one_smul]),F y,hbound⟩

end Transfer
