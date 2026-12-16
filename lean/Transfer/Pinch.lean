import Transfer.Collapse
import Transfer.Sew.GluingChainQuotient

open SystolicGrowth.Sewn Set Metric
open scoped UpperHalfPlane
namespace Transfer

abbrev Twins {h : ℕ} (X : ClosedHyperbolicSurface h) (C : ℝ) (g : ℕ) :=
  ExerciseGluingPreparation C g 2 (fun _ => h) (fun _ => X)

variable {h g : ℕ} {X : ClosedHyperbolicSurface h} {C : ℝ}

def Matched (P : Twins X C g) (o : ℍ) : Prop :=
  (P.centers 0).2 = o ∧ (P.centers 1).1 = o

theorem matched_pair (P : Twins X C g) : ∃ (Q : Twins X C g) (o : ℍ), Matched Q o := by
  let Q : Twins X C g := { P with
    centers := fun i => if i = 0 then P.centers 0 else (P.centers 0).swap
    separated := by
      intro i
      split
      · exact P.separated 0
      · exact X.orbit_separation_symm _ _ _ (P.separated 0) }
  exact ⟨Q,(P.centers 0).2,rfl,rfl⟩

structure Pinch (P : Twins X C g) (o : ℍ) where
  map : P.GluedCarrier → X.Carrier
  cont : Continuous map
  close : ∀ p : P.ChainPieces, dist (map (P.gluedMk p)) p.2.val ≤ 2 * gluingRadius C g
  seam : ∀ (k : Fin (2-1)) z, map (P.gluedMk (P.seamSource k z)) = project X o

theorem make_pinch (P : Twins X C g) {o : ℍ} (hm : Matched P o)
    (hs : 4 * gluingRadius C g < X.systole) : Nonempty (Pinch P o) := by
  obtain ⟨k,hk,hcut,hclose⟩ := collapse X o P.radius_pos hs
  let f (p : P.ChainPieces) := k p.2.val
  have cf : Continuous f := continuous_sigma (fun _ => hk.comp continuous_subtype_val)
  have cut {w : ℍ} (hw : w = o) (z : sphere w (gluingRadius C g)) :
      k (project X z.val) = project X o := by
    apply hcut
    exact (project_dist X _ _).trans (by rw [← hw,dist_comm]; exact (mem_sphere.mp z.property).le)
  have src (i : Fin (2-1)) (z) : f (P.seamSource i z) = project X o := by
    have hi : gluingChainEdgeLeft i = (0 : Fin 2) := Fin.ext (by
      change i.val = 0; omega)
    exact cut (by rw [hi]; exact hm.1) z
  have tgt (i : Fin (2-1)) (z) : f (P.seamTarget i z) = project X o := by
    have hi : gluingChainEdgeRight i = (1 : Fin 2) := Fin.ext (by
      change i.val + 1 = 1; omega)
    exact cut (w := (P.centers (gluingChainEdgeRight i)).1) (by rw [hi]; exact hm.2)
      (gluingBoundaryCircleIsometry _ _ _ z)
  have respects (a b : P.ChainPieces) (hab : P.chainSetoid.r a b) : f a = f b := by
    change Relation.EqvGen P.chainRelation a b at hab
    induction hab with
    | rel a b h =>
      obtain ⟨i,z,rfl,rfl⟩ := h
      exact (src i z).trans (tgt i z).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb
  exact ⟨⟨Quotient.lift f respects,cf.quotient_lift respects,fun p => hclose _,src⟩⟩

end Transfer
