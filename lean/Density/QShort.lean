import Density.QCoordinates
import Density.ManyVectors

open NumberField Module Matrix Finset
open scoped NumberField Classical MatrixGroups
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {σ : Places E} {b : 𝓞 E}

def small (s : Signature σ (-1) b) (g : SL(2,ℝ)) (R : ℝ) (x : Order b) : Prop :=
  (∀ i j, |(s.matrix x * g.val) i j| ≤ R) ∧
    ∀ τ : Places E, ‖τ (↑(nrd x : 𝓞 E) : E)‖ ≤ 4*R^2

theorem small_element (s : Signature σ (-1) b) (g : SL(2,ℝ)) (z : Axis E → ℤ) {R : ℝ}
    (h : ∀ p, |(frameMat σ b g *ᵥ fun i => (z i:ℝ)) p| ≤ R) :
    small s g R (element b z) := by
  let M := s.matrix (element b z) * g.val
  have hflat (i : Fin 4) : |flatten M i| ≤ R := by rw [← frame_split]; exact h _
  have hm (i j : Fin 2) : |M i j| ≤ R := by
    fin_cases i <;> fin_cases j
    · exact hflat 0
    · exact hflat 1
    · exact hflat 2
    · exact hflat 3
  refine ⟨hm, fun τ => ?_⟩
  rw [norm_eq_eval]
  by_cases ht : τ = σ
  · subst τ
    have hd : M.det = evalInt σ (nrd (element b z)) := by
      unfold M
      rw [det_mul,g.det_coe,mul_one,s.det_matrix]
    rw [← hd,Matrix.det_fin_two]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hr := (abs_nonneg _).trans (hm 0 0)
    nlinarith [mul_le_mul (hm 0 0) (hm 1 1) (abs_nonneg _) hr,
      mul_le_mul (hm 0 1) (hm 1 0) (abs_nonneg _) hr]
  let t := Real.sqrt (-evalInt τ b)
  have hsq (i : Fin 4) :
      (![1,1,t,t] i * evalInt τ (coordinate z i))^2 ≤ R^2 := by
    have hi := h (i,τ)
    rw [frame_apply,frame,ite_eq_right ht,definiteFrame,Matrix.mulVec_diagonal] at hi
    exact sq_le_sq.mpr (hi.trans (le_abs_self R))
  have he : evalInt τ (nrd (element b z)) =
      (1*evalInt τ (coordinate z 0))^2 + (1*evalInt τ (coordinate z 1))^2 +
      (t*evalInt τ (coordinate z 2))^2 + (t*evalInt τ (coordinate z 3))^2 := by
    have ht' : t^2 = -evalInt τ b := Real.sq_sqrt (neg_pos.mpr (s.definite τ ht).2).le
    simp only [element,nrd_eq,map_add,map_sub,map_mul,map_pow,map_neg,map_one,mul_pow,ht']
    ring
  rw [he,abs_of_nonneg (by positivity)]
  have hh := add_le_add (add_le_add (add_le_add (hsq 0) (hsq 1)) (hsq 2)) (hsq 3)
  exact hh.trans (by linarith)

def covol (b : 𝓞 E) : ℝ := 4 * ((Ideal.span {b}).absNorm:ℝ) * (discr E).natAbs^2

omit [IsTotallyReal E] in
theorem covol_pos (hb : b ≠ 0) : 0 < covol b := by
  have hi : Ideal.span {b} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hb
  have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have := Int.natAbs_pos.mpr (discr_ne_zero E)
  unfold covol
  positivity

theorem many_short (s : Signature σ (-1) b) (g : SL(2,ℝ)) {M R : ℝ}
    (hm : 0 ≤ M) (hr : 0 < R) (h : M * covol b < R ^ (4 * finrank ℚ E)) :
    ∃ t : Finset (Order b), M < t.card ∧ ∀ x ∈ t, small s g R x := by
  have he : |(frameMat σ b g).det| = covol b := det_frameMat s g
  have hne : (frameMat σ b g).det ≠ 0 := abs_pos.mp (by
    rw [he]
    exact covol_pos (fun e => s.split.ne' (by rw [e,map_zero])))
  have hd : Fintype.card (Axis E) = 4 * finrank ℚ E := by
    change Fintype.card (Fin 4 × (E →+* ℂ)) = _
    rw [Fintype.card_prod,Fintype.card_fin,Embeddings.card]
  obtain ⟨t,ht,hs⟩ := Lattice.many_vectors (frameMat σ b g) hne hm hr (by rwa [he,hd])
  refine ⟨t.image (element b),by rwa [card_image_of_injective _ (element_inj b)],?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact small_element s g z (hs z hz)

end Density.Quat
