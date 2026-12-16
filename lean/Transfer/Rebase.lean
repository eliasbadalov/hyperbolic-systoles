import Transfer.Route

open Set
namespace Transfer

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
    {S : Set M} {F : M → N} {L R : ℝ}

/-- No shortest representative in a subgroup is needed. Rebase the
deck displacement at one seam contact and take a fresh minimizing arc.
The isometry sends the missing initial part to a closing path of the
same length. -/
theorem SeamEstimates.short (e : SeamEstimates S F L R)
    (arcs : ∀ x y : M, x ≠ y → ∃ c, Arc c 0 (dist x y) ∧ c 0 = x ∧ c (dist x y) = y)
    (τ : M → M) (hτ : Isometry τ) (free : ∀ x, τ x ≠ x) (stable : MapsTo τ S S)
    (wind : ∀ {c : ℝ → M} {a b}, Arc c a b → τ (c a) = c b → MapsTo c (Icc a b) S → L ≤ b-a)
    (plain : ∀ {c : ℝ → M} {a b}, Arc c a b → τ (c a) = c b → MapsTo c (Icc a b) Sᶜ →
      F (c a) ≠ F (c b) ∧ dist (F (c a)) (F (c b)) ≤ b-a+4*R)
    (x : M) (hs : dist x (τ x) < L) :
    ∃ y : M, F y ≠ F (τ y) ∧ dist (F y) (F (τ y)) ≤ dist x (τ x) + 4*R := by
  obtain ⟨c,h,h0,h1⟩ := arcs x (τ x) (free x).symm
  by_cases hmiss : MapsTo c (Icc 0 (dist x (τ x))) Sᶜ
  · exact ⟨x,by simpa only [h0,h1,sub_zero] using plain h (by rw [h0,h1]) hmiss⟩
  change ¬ ∀ t ∈ Icc 0 (dist x (τ x)), c t ∉ S at hmiss
  push Not at hmiss
  obtain ⟨t,ht,hts⟩ := hmiss
  have he : dist (c t) (τ (c t)) ≤ dist x (τ x) := by
    have ha := h.between le_rfl ht.1 ht.2
    have hb := h.between ht.1 ht.2 le_rfl
    rw [h0] at ha
    rw [h1] at hb
    have hd := dist_triangle (c t) (τ x) (τ (c t))
    rw [hτ.dist_eq] at hd
    linarith
  obtain ⟨d,hd,ha,hb⟩ := arcs (c t) (τ (c t)) (free _).symm
  have hlt := he.trans_lt hs
  have ho : ¬ MapsTo d (Icc 0 (dist (c t) (τ (c t)))) S := by
    intro hi
    have := wind hd (by rw [ha,hb]) hi
    linarith
  have hg := e.one_return hd (by rw [ha]; exact hts) (by rw [hb]; exact stable hts)
    ho (by simpa using hlt)
  rw [ha,hb,sub_zero] at hg
  exact ⟨c t,hg.1,hg.2.trans (by linarith)⟩

end Transfer
