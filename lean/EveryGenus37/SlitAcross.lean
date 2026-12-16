import EveryGenus37.SlitEdges

/-!
Transfer a short arc between two points of the same seam. Use the
actual boundary relative homotopy and exact negation of the circle
coordinate, without deleting the other lifted slits.
-/

open Density Set
open scoped UpperHalfPlane Classical unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit.SheetMap

variable {Z : Type*} [TopologicalSpace Z] {L : ℝ}
  {ι : Type} {p q : ℕ} {X : Surface p} {a : ι → Frames}
  {Y : Surface q} {u : ι → Frames}
  {b : Bool} {J : ι × AddCircle L → Z} {P : SheetMap X a b J}

theorem send_bank (P : SheetMap X a b J) (i : ι) (γ : X.Γ) (z : AddCircle L) :
    P.send (boundaryMany P.positive (disjoint_of_spaced P.positive P.spaced) (i,γ) z) =
      J (i,orient b z) := by
  have h := P.agree i γ (orient b z)
  rw [orient_twice] at h
  exact h

theorem bank_injective {W : ι → Frames} [DecidableEq ι] (hL : 0 < L)
    (hd : DisjointCuts W L) (i : ι) : Function.Injective (boundaryMany hL hd i) := by
  have hc (z : AddCircle L) : (boundaryMany hL hd i z).val.2 i = z :=
    congrArg (fun x : Cut (W i) L => x.val.2) (DFunLike.congr_fun (forget_boundary hL hd i) z)
  intro x y he
  exact (hc x).symm.trans ((congrArg (fun p : Many W L => p.val.2 i) he).trans (hc y))

private theorem opposite_orientation (b : Bool) (z : AddCircle L) :
    orient (!b) (-z) = orient b z := by
  cases b <;> simp [orient]

theorem across (Q : SheetMap Y u (!b) J) (hx : L ≤ sys X)
    {i : ι} {s t : AddCircle L} {f : Arrow J (i,s) (i,t)} {d : ℝ}
    (hf : P.Arc (i,s) (i,t) f d) (hd : d < L/2) :
    Q.Arc (i,s) (i,t) f d := by
  obtain ⟨δ,c,hc,lc⟩ := hf.2 1
  have h := displacement c hf.1 lc
  rw [coord,coord,one_smul] at h
  have he : δ = 1 := by
    by_contra hne
    have dir : Directed (path (a i)) L := fun v _ w _ => path_isometry _ v w
    exact (h.trans_lt hd).not_ge (other_lift_cost hx dir
      (norm_mem P.positive s) (norm_mem P.positive t) δ hne)
  subst δ
  let hP := disjoint_of_spaced P.positive P.spaced
  let hQ := disjoint_of_spaced Q.positive Q.spaced
  obtain ⟨β,hβ,len⟩ := short_parallel P.positive P.spaced hP (i,1) (orient b s) (orient b t)
    c (lc.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos P.positive)).mpr hd))
  have h0 : β 0 = orient b s := bank_injective P.positive hP (i,1)
    ((hβ.fst_eq_snd (show (0:I) ∈ ({0,1} : Set I) from Or.inl rfl)).symm.trans c.source)
  have h1 : β 1 = orient b t := bank_injective P.positive hP (i,1)
    ((hβ.fst_eq_snd (show (1:I) ∈ ({0,1} : Set I) from Or.inr rfl)).symm.trans c.target)
  refine ⟨hf.1,fun γ => ?_⟩
  let B := boundaryMany Q.positive hQ (i,γ)
  let k : Path (Q.point (i,s) γ) (Q.point (i,t) γ) :=
    ⟨⟨fun v => B (-β v), B.continuous.comp β.continuous.neg⟩,
      congrArg B (show -β 0 = orient (!b) s by rw [h0,orient_neg]),
      congrArg B (show -β 1 = orient (!b) t by rw [h1,orient_neg])⟩
  refine ⟨γ,k,?_,?_⟩
  · have eq : P.send.comp ((boundaryMany P.positive hP (i,1)).comp β) =
        Q.send.comp k.toContinuousMap := by
      apply ContinuousMap.ext
      intro v
      change P.send (boundaryMany P.positive hP (i,1) (β v)) =
        Q.send (boundaryMany Q.positive hQ (i,γ) (-β v))
      rw [send_bank,send_bank,opposite_orientation]
    have hom := hβ.comp_continuousMap P.send
    rw [eq] at hom
    exact (mapped_agree P.send Q.send c k (P.proj_point _ 1) (P.proj_point _ 1)
      (Q.proj_point _ γ) (Q.proj_point _ γ) hom).symm.trans hc
  · have eq : (fun v => (k v).val.1) = (fun v => (B (β v)).val.1) := by
      funext v
      change path (translates Y u (i,γ)) ‖-β v‖ = path (translates Y u (i,γ)) ‖β v‖
      rw [norm_neg]
    rw [eq]
    exact (boundary_cost Q.positive hQ (i,γ) β).trans (len.trans lc)

theorem switch (Q : SheetMap Y u (!b) J) (hx : L ≤ sys X)
    {x y : ι × AddCircle L} {f : Arrow J x y} {d : ℝ}
    (hf : P.Arc x y f d) (hd : d < L/4) : Q.Arc x y f d := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  have he : i = j := by
    by_contra hne
    obtain ⟨δ,hδ⟩ := translate_cost hf
    have h := P.spaced (i,1) (j,δ) (fun h => hne (congrArg Prod.fst h))
      _ (norm_mem P.positive s) _ (norm_mem P.positive t)
    change L/4 ≤ dist (((1 : Frames) * a i) • vertical ‖s‖)
      (((δ : Frames) * a j) • vertical ‖t‖) at h
    rw [one_mul,mul_smul] at h
    exact hd.not_ge (h.trans hδ)
  subst j
  exact across Q hx hf (by linarith [P.positive])

end EveryGenus37.Slit.SheetMap

