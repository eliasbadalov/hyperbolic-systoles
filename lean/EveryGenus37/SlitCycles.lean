import EveryGenus37.SlitAcross

/-!
The matched-parameter estimate rules out two-seam short returns, including
arbitrary deck choices on each side. Together with the cut contraction
and side-switching lemmas this settles all finite seam words.
-/

open Density Set
open scoped UpperHalfPlane Classical unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit

variable {Z : Type*} [TopologicalSpace Z] {L : ℝ} {p q r : ℕ} {X : Surface p} {Y : Surface q}
  {a u : Fin (r+1) → Frames} {J : Fin (r+1) × AddCircle L → Z}
  {P : SheetMap X a true J} {Q : SheetMap Y u false J}
  {x y : Fin (r+1) × AddCircle L} {f : Arrow J x y} {g : Arrow J y x} {d e : ℝ}

theorem same_label (matchup : Matched X Y L (fun i => path (a i)) (fun i => path (u i)))
    (hf : P.Arc x y f d) (hg : Q.Arc y x g e) (len : d+e < L) : x.1 = y.1 := by
  by_contra hne
  obtain ⟨γ,hγ⟩ := SheetMap.translate_cost hf
  obtain ⟨δ,hδ⟩ := SheetMap.translate_cost hg
  have h := (matchup.2.2 x.1 y.1 hne _ (norm_mem P.positive x.2)
    _ (norm_mem P.positive y.2) γ δ⁻¹).2.2
  change dist (path (u y.1) ‖y.2‖) ((δ : Frames) • path (u x.1) ‖x.2‖) ≤ e at hδ
  rw [dist_comm, ← dist_smul (δ : Frames)⁻¹, inv_smul_smul] at hδ
  exact len.not_ge (h.le.trans (add_le_add hγ hδ))

set_option maxHeartbeats 500000 in
theorem matched_pair (hx : L ≤ sys X) (hy : L ≤ sys Y)
    (matchup : Matched X Y L (fun i => path (a i)) (fun i => path (u i)))
    (hf : P.Arc x y f d) (hg : Q.Arc y x g e) (len : d+e < L) :
    f.trans g = Path.Homotopic.Quotient.refl (J x) := by
  have h := same_label matchup hf hg len
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  change i = j at h
  subst j
  by_cases hd : d < L/2
  · exact SheetMap.solo (P := Q) hy (SheetMap.merge (P := Q)
      (SheetMap.across (P := P) Q hx hf hd) hg) len
  exact SheetMap.solo (P := P) hx (SheetMap.merge (P := P) hf
    (SheetMap.across (P := Q) P hy hg (by linarith))) len

theorem flip_trivial {A B : Z} {v : Path.Homotopic.Quotient A B}
    {w : Path.Homotopic.Quotient B A}
    (h : v.trans w = Path.Homotopic.Quotient.refl A) :
    w.trans v = Path.Homotopic.Quotient.refl B := by
  have hv : w = v.symm := by
    calc
      w = (v.symm.trans v).trans w := by simp
      _ = v.symm.trans (v.trans w) := Path.Homotopic.Quotient.trans_assoc ..
      _ = _ := by rw [h]; simp
  rw [hv]; simp

def seamSteps (P : SheetMap X a true J) (Q : SheetMap Y u false J) : Edges J
  | true => P.Arc
  | false => Q.Arc

set_option maxHeartbeats 600000 in
theorem seam_contracts (hx : L ≤ sys X) (hy : L ≤ sys Y)
    (matchup : Matched X Y L (fun i => path (a i)) (fun i => path (u i)))
    (P : SheetMap X a true J) (Q : SheetMap Y u false J) (n : ℕ) :
    Contracts (seamSteps P Q) L n := by
  apply contracts
  · intro b x y f d hf
    cases b <;> exact hf.1
  · intro b x y z f g d e hf hg
    cases b
    · exact SheetMap.merge (P := Q) hf hg
    · exact SheetMap.merge (P := P) hf hg
  · intro b x y f d hf hd
    cases b
    · exact SheetMap.switch (P := Q) P hy hf hd
    · exact SheetMap.switch (P := P) Q hx hf hd
  · intro b x f d hf hd
    cases b
    · exact SheetMap.solo (P := Q) hy hf hd
    · exact SheetMap.solo (P := P) hx hf hd
  · intro b x y f g d e hf hg len
    cases b
    · exact flip_trivial (matched_pair (P := P) (Q := Q) hx hy matchup hg hf (by linarith))
    · exact matched_pair (P := P) (Q := Q) hx hy matchup hf hg len

end EveryGenus37.Slit

