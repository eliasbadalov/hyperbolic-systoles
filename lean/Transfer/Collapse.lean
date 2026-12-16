import Transfer.Crush

open Set Metric SystolicGrowth.Sewn
open scoped UpperHalfPlane
namespace Transfer

variable {g : ℕ} (X : ClosedHyperbolicSurface g)

theorem project_dist (z w : ℍ) : dist (project X z) (project X w) ≤ dist z w := by
  change X.liftOrbitDist z w ≤ dist z w
  simpa only [one_smul] using X.liftOrbitDist_le z w 1

theorem collapse (o : ℍ) {r : ℝ} (hr : 0 < r) (hs : 4*r < X.systole) :
    ∃ f : X.Carrier → X.Carrier, Continuous f ∧
      (∀ z, dist (project X o) z ≤ r → f z = project X o) ∧
      (∀ z, dist (f z) z ≤ 2*r) := by
  classical
  let D (p : X.Carrier) := dist (project X o) p
  have hd : Continuous D := continuous_const.dist continuous_id
  let A := {p | D p ≤ 2*r}
  let B := {p | 2*r ≤ D p}
  have ha : IsClosed A := isClosed_le hd continuous_const
  have hb : IsClosed B := isClosed_le continuous_const hd
  obtain ⟨l,hl,he,hdist⟩ := track X (r := 2*r) (by linarith) (fun _ : A => o)
    continuous_const Subtype.val continuous_subtype_val (fun p => p.property)
  have hex (p : A) : dist o (l p) = D p.val := by
    obtain ⟨w,hw,hmin⟩ := project_nearest X o p
    change dist o w = D p.val at hmin
    have hh : D p.val ≤ 2*r := p.property
    have hu := project_unique X ((he p).trans hw.symm) (by
      have h₁ := dist_triangle (l p) o w
      rw [dist_comm (l p) o] at h₁
      linarith [hdist p])
    rw [hu,hmin]
  obtain ⟨k,hk,hk₀,hk₁,hk₂⟩ := collapse_plane o hr
  let f (p) := if h : p ∈ A then project X (k (l ⟨p,h⟩)) else p
  have hf (p) (hp : p ∈ B) : f p = p := by
    unfold f
    split
    · rename_i h
      rw [hk₁ _ (by rw [hex]; exact hp),he]
    · rfl
  have hfa : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (project X) := continuous_quotient_mk'
    apply (hc.comp (hk.comp hl)).congr
    intro p
    simp only [Function.comp_apply,domRestrict_apply,f,dite_eq_left p.property]
  have hfb : ContinuousOn f B := continuousOn_id.congr hf
  have hab : A ∪ B = univ := eq_univ_of_forall (fun p => le_total (D p) (2*r))
  refine ⟨f,continuousOn_univ.mp (by rw [← hab]; exact hfa.union_of_isClosed hfb ha hb),?_,?_⟩
  · intro z hz
    change D z ≤ r at hz
    have h : z ∈ A := show D z ≤ 2*r by linarith
    unfold f
    rw [dite_eq_left h,hk₀ _ (by rw [hex]; exact hz)]
  · intro z
    unfold f
    split
    · rename_i h
      have hc := (project_dist X _ _).trans (hk₂ (l ⟨z,h⟩))
      rw [he] at hc
      exact hc
    · rw [dist_self]; positivity

end Transfer
