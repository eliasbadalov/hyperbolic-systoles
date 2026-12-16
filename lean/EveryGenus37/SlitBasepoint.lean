import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! A free contraction of a loop gives an endpoint-fixed contraction.
Deform the path through the square keeping the ends at its bottom
corners. The final three sides map to a path and its reverse because
the top is constant and the two vertical sides agree. -/

open Set
open scoped unitInterval
noncomputable section
namespace EveryGenus37.Slit

private def clamp (x : ℝ) : I :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp_continuous : Continuous clamp :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem clamp_le {x : ℝ} (h : x ≤ 0) : clamp x = 0 :=
  Subtype.ext (max_eq_left ((min_le_right _ _).trans h))

private theorem clamp_ge {x : ℝ} (h : 1 ≤ x) : clamp x = 1 :=
  Subtype.ext (by change max 0 (min 1 x) = (1:ℝ); rw [min_eq_left h, max_eq_right zero_le_one])

private def peak (t : I) := clamp (min (3 * (t:ℝ)) (3 * (1 - (t:ℝ))))

private def bend (u t : I) := clamp ((t:ℝ) + u * (2 * (t:ℝ) - 1))

private theorem peak_continuous : Continuous peak := clamp_continuous.comp (by fun_prop)

private theorem bend_continuous : Continuous (fun p : I × I => bend p.1 p.2) :=
  clamp_continuous.comp (by fun_prop)

private theorem bend_zero (t : I) : bend 0 t = t := by
  apply Subtype.ext
  change max 0 (min 1 ((t:ℝ) + (0:ℝ) * (2 * (t:ℝ) - 1))) = t
  rw [zero_mul, add_zero, min_eq_right t.property.2, max_eq_right t.property.1]

private theorem bend_cases (t : I) : bend 1 t = 0 ∨ bend 1 t = 1 ∨ peak t = 1 := by
  rcases le_total (3 * (t:ℝ)) 1 with h | h
  · exact Or.inl (clamp_le (by change (t:ℝ) + 1 * (2 * (t:ℝ) - 1) ≤ 0; linarith))
  rcases le_total 2 (3 * (t:ℝ)) with h' | h'
  · exact Or.inr (Or.inl (clamp_ge (by change 1 ≤ (t:ℝ) + 1 * (2 * (t:ℝ) - 1); linarith)))
  exact Or.inr (Or.inr (clamp_ge (le_min h (by linarith))))

private theorem peak_zero : peak 0 = 0 := clamp_le (min_le_of_left_le (by simp))
private theorem peak_one : peak 1 = 0 := clamp_le (min_le_of_right_le (by simp))

theorem free_to_based {E : Type*} [TopologicalSpace E] {c : C(I,E)} {x : E}
    (h : c.HomotopicWith (ContinuousMap.const I x) (fun f => f 0 = f 1)) :
    c.HomotopicRel (ContinuousMap.const I (c 0)) {0,1} := by
  obtain ⟨H⟩ := h
  have he (u : I) : H (u,0) = H (u,1) := H.prop u
  let d : C(I,E) := ⟨fun t => H (peak t,0), H.continuous.comp
    (peak_continuous.prodMk continuous_const)⟩
  have h₁ : c.HomotopicRel d {0,1} := by
    refine ⟨{ toFun := fun p => H (min p.1 (peak p.2), bend p.1 p.2)
              continuous_toFun := H.continuous.comp
                ((continuous_fst.min (peak_continuous.comp continuous_snd)).prodMk bend_continuous)
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro t
      rw [min_eq_left (show (0:I) ≤ peak t from bot_le), bend_zero, H.apply_zero]
    · intro t
      change H (min 1 (peak t), bend 1 t) = H (peak t,0)
      rw [min_eq_right (show peak t ≤ (1:I) from le_top)]
      rcases bend_cases t with ht | ht | ht
      · rw [ht]
      · rw [ht, he]
      · rw [ht, H.apply_one, H.apply_one]; rfl
    · intro u t ht
      change H (min u (peak t), bend u t) = c t
      rcases ht with rfl | ht
      · have h0 : bend u 0 = 0 := by apply clamp_le; simp [u.property.1]
        rw [peak_zero, min_eq_right (show (0:I) ≤ u from bot_le), h0, H.apply_zero]
      · rw [mem_singleton_iff] at ht
        subst t
        have h1 : bend u 1 = 1 := by
          apply clamp_ge
          change (1:ℝ) ≤ 1 + (u:ℝ) * (2 * (1:ℝ) - 1)
          linarith [u.property.1]
        rw [peak_one, min_eq_right (show (0:I) ≤ u from bot_le), h1, H.apply_zero]
  apply h₁.trans
  refine ⟨{ toFun := fun p => H (min (unitInterval.symm p.1) (peak p.2), 0)
            continuous_toFun := H.continuous.comp
              (((unitInterval.continuous_symm.comp continuous_fst).min
                (peak_continuous.comp continuous_snd)).prodMk continuous_const)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    rw [unitInterval.symm_zero, min_eq_right (show peak t ≤ (1:I) from le_top)]; rfl
  · intro t
    rw [unitInterval.symm_one, min_eq_left (show (0:I) ≤ peak t from bot_le), H.apply_zero]; rfl
  · intro u t ht
    change H (min (unitInterval.symm u) (peak t), 0) = H (peak t,0)
    have hp : peak t = 0 := by
      rcases ht with rfl | ht
      · exact peak_zero
      · rw [mem_singleton_iff] at ht
        subst t
        exact peak_one
    rw [hp, min_eq_right (show (0:I) ≤ unitInterval.symm u from bot_le)]

end EveryGenus37.Slit

