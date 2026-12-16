import Transfer.Equivariance
import Mathlib.Topology.Homotopy.Lifting

open Set SystolicGrowth.Sewn
open scoped UpperHalfPlane unitInterval
namespace Transfer

/-- Surjectivity by pushing a path between arbitrary translates off the
hole. The map j need only compare to the original inclusion within r.
The nearest lift at its starting point fixes the deck label. -/
theorem onto {g : ℕ} (X : ClosedHyperbolicSurface g) (o : ℍ)
    (hav : IsPathConnected {w | project X w ≠ project X o})
    (hc : IsCoveringMap (project X))
    {M W G : Type*} [TopologicalSpace M] [TopologicalSpace W] [Group G]
    (π : M → W) (hp : IsCoveringMap π) (hs : Function.Surjective π)
    (ρ : G → M → M) (trans : ∀ x y, π y = π x → ∃ a, ρ a x = y)
    (F : M → ℍ) (hF : Continuous F) (f : G →* X.deckGroup)
    (heq : ∀ a y, F (ρ a y) = f a • F y)
    {r : ℝ} (hr : 2*r < X.systole)
    (j : {q : X.Carrier // q ≠ project X o} → W) (hj : Continuous j)
    (hnear : ∀ y q, π y = j q → dist (project X (F y)) q.val ≤ r) :
    Function.Surjective f := by
  obtain ⟨u,hu⟩ := (isPathConnected_iff.mp hav).1
  let q : {q : X.Carrier // q ≠ project X o} := ⟨project X u,hu⟩
  obtain ⟨x,hx⟩ := hs (j q)
  obtain ⟨w,hw,hd⟩ := project_nearest X (F x) q.val
  have hclose := hd.trans_le (hnear x q hx)
  have hstart : project X w ≠ project X o := by rw [hw]; exact q.property
  intro γ
  have hend : project X (γ • w) ≠ project X o := by rw [project_smul]; exact hstart
  obtain ⟨c,hc'⟩ := hav.joinedIn w hstart (γ • w) hend
  let p (t : I) : {q : X.Carrier // q ≠ project X o} := ⟨project X (c t),hc' t⟩
  have hp' : Continuous p := (hc.continuous.comp c.continuous).subtype_mk _
  have h₀ : p 0 = q := Subtype.ext (by change project X (c 0) = _; rw [c.source,hw])
  have h₁ : p 1 = q := Subtype.ext (by change project X (c 1) = _; rw [c.target,project_smul,hw])
  obtain ⟨l,hl,hl₀⟩ := hp.exists_path_lifts ⟨j ∘ p,hj.comp hp'⟩ x (by
    change j (p 0) = _
    rw [h₀,hx])
  have hπ (t : I) : π (l t) = j (p t) := congrFun hl t
  obtain ⟨a,ha⟩ := trans x (l 1) (by rw [hπ,h₁,hx])
  have close (t : I) : dist (project X (F (l t))) (project X (c t)) ≤ r :=
    hnear _ (p t) (hπ t)
  obtain ⟨α,hα,he,hd'⟩ := track X hr (F ∘ l) (hF.comp l.continuous)
    (project X ∘ c) (hc.continuous.comp c.continuous) close
  have eq : α = c := by
    apply hc.eq_of_comp_eq hα c.continuous (funext he) 0
    apply project_unique X (he 0)
    have h := hd' 0
    simp only [Function.comp_apply,hl₀] at h
    rw [c.source]
    have h' := dist_triangle (α 0) (F x) w
    rw [dist_comm (α 0) (F x)] at h'
    linarith
  have hh := hd' 1
  rw [eq,c.target,Function.comp_apply,← ha,heq] at hh
  refine ⟨a,cancel_action X (F x) ?_⟩
  apply project_unique X (by rw [project_smul,project_smul])
  have htri := dist_triangle (f a • F x) (γ • w) (γ • F x)
  rw [dist_smul,dist_comm w (F x)] at htri
  linarith

end Transfer
