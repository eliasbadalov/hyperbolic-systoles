import Transfer.Pinch
import Transfer.Onto
import Transfer.Avoid

open SystolicGrowth.Sewn Set Metric
open scoped UpperHalfPlane
namespace Transfer

variable {h g : ℕ} {X : ClosedHyperbolicSurface h} {C : ℝ}
    {P : Twins X C g} {o : ℍ}

def Push (X : ClosedHyperbolicSurface h) (o : ℍ) (r : ℝ) : Prop :=
  ∃ b : {q : X.Carrier // q ≠ project X o} → X.Carrier,
    Continuous b ∧ (∀ q, b q ∉ X.orbitBall o r) ∧ ∀ q, dist (b q) q.val ≤ 4*r

theorem Pinch.inside (D : Pinch P o) (hm : Matched P o)
    (push : Push X o (gluingRadius C g)) :
    ∃ j : {q : X.Carrier // q ≠ project X o} → P.GluedCarrier,
      Continuous j ∧ ∀ q, dist (D.map (j q)) q.val ≤ 6 * gluingRadius C g := by
  obtain ⟨b,hb,hout,hd⟩ := push
  have hkeep (q) : b q ∈ X.puncturedComponentSet (P.centers 0).1 (P.centers 0).2
      (gluingRadius C g) (0 : Fin 2) := by
    simp [ClosedHyperbolicSurface.puncturedComponentSet,
      ClosedHyperbolicSurface.punctureDeletedSet,hm.1,hout q]
  let v (q) : P.ChainComponent 0 := ⟨b q,hkeep q⟩
  let p (q) : P.ChainPieces := ⟨0,v q⟩
  have hp : Continuous p := continuous_sigmaMk.comp (hb.subtype_mk hkeep)
  refine ⟨P.gluedMk ∘ p,P.gluedMk_continuous.comp hp,?_⟩
  intro q
  have hx : dist (D.map (P.gluedMk (p q))) (b q) ≤ 2 * gluingRadius C g := D.close (p q)
  exact (dist_triangle _ (b q) _).trans (by simp only [Function.comp_apply]; linarith [hd q])

theorem Pinch.lift (D : Pinch P o) (hm : Matched P o)
    (push : Push X o (gluingRadius C g)) (small : 12 * gluingRadius C g < X.systole)
    (e : ℂ ≃ₜ ℍ) (hc : IsCoveringMap (project X))
    {M G : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] (π : M → P.GluedCarrier) (hp : IsCoveringMap π) (hs : Function.Surjective π)
    (ρ : G → M → M)
    (trans : ∀ x y, π y = π x → ∃ a, ρ a x = y)
    (h₁ : ∀ y, ρ 1 y = y) (h₂ : ∀ a b y, ρ (a*b) y = ρ a (ρ b y))
    (hr : ∀ a, Continuous (ρ a)) (ha : ∀ a y, π (ρ a y) = π y) :
    ∃ (F : M → ℍ) (f : G →* X.deckGroup),
      Continuous F ∧ (∀ y, project X (F y) = D.map (π y)) ∧
      Function.Surjective f ∧ ∀ a y, F (ρ a y) = f a • F y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨u,hu,_⟩ := project_nearest X UpperHalfPlane.I (D.map (π x))
  obtain ⟨F,⟨_,he⟩,_⟩ := hc.existsUnique_continuousMap_lifts
    ⟨D.map ∘ π,D.cont.comp hp.continuous⟩ x u hu
  have hF (y) : project X (F y) = D.map (π y) := congrFun he y
  obtain ⟨f,hf⟩ := equivariant X ρ F x hc h₁ h₂ hr F.continuous
    (fun a y => by rw [hF,hF,ha])
  refine ⟨F,f,F.continuous,hF,?_,hf⟩
  obtain ⟨j,hj,hnear⟩ := D.inside hm push
  apply onto X o (avoid e X o) hc π hp hs ρ trans F F.continuous f hf
    (r := 6 * gluingRadius C g) (by linarith) j hj
  intro y q h
  rw [hF,h]
  exact hnear q

end Transfer
