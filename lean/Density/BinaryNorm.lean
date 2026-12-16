import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.LinearCombination

open Finset
namespace Density.Quat

/-- Every element of an odd finite field is a sum of two squares.
If the two translates of the squares missed each other, the sum
of the two characters would be nonpositive everywhere and negative
at zero, contradicting orthogonality. -/
theorem finite_squares {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0) (b : F) :
    ∃ u v : F, u^2 + v^2 = b := by
  classical
  let _ := Fintype.ofFinite F
  have hchar : ringChar F ≠ 2 := by
    intro he
    have h := ringChar.spec F (ringChar F)
    exact h2 (by simpa [he] using h.mpr (dvd_refl _))
  suffices ∃ x : F, IsSquare x ∧ IsSquare (b-x) by
    obtain ⟨x,⟨u,hu⟩,⟨v,hv⟩⟩ := this
    exact ⟨u,v,by rw [pow_two,pow_two,← hu,← hv,add_sub_cancel]⟩
  by_contra! hn
  have hle (x : F) : quadraticChar F x ≤ 1 := by
    by_cases hx : x = 0
    · rw [hx,quadraticChar_zero]; decide
    by_cases h : IsSquare x
    · exact ((quadraticChar_one_iff_isSquare hx).mpr h).le
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr h]
    decide
  have hs (x : F) (_ : x ∈ univ) : quadraticChar F x + quadraticChar F (b-x) ≤ 0 := by
    by_cases h : IsSquare x
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr (hn x h)]
      have := hle x
      omega
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr h]
    have := hle (b-x)
    omega
  have h0 : quadraticChar F 0 + quadraticChar F (b-0) < 0 := by
    rw [quadraticChar_zero, quadraticChar_neg_one_iff_not_isSquare.mpr (hn 0 ⟨0,by simp⟩)]
    decide
  have he := Finset.sum_lt_sum hs ⟨0,mem_univ _,h0⟩
  have hperm : ∑ x : F, quadraticChar F (b-x) = ∑ x : F, quadraticChar F x :=
    Equiv.sum_comp (Equiv.subLeft b) _
  rw [sum_add_distrib,hperm,quadraticChar_sum_zero hchar,sum_const_zero,add_zero] at he
  exact lt_irrefl _ he

theorem smooth_squares {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0) (b : F)
    (hb : b = 0 → IsSquare (-1:F)) :
    ∃ u v c : F, u^2 + v^2 = b ∧ 2*u*c = 1 := by
  suffices ∃ u v : F, u^2 + v^2 = b ∧ u ≠ 0 by
    obtain ⟨u,v,h,hu⟩ := this
    exact ⟨u,v,_,h,mul_inv_cancel₀ (mul_ne_zero h2 hu)⟩
  by_cases h : b = 0
  · obtain ⟨v,hv⟩ := hb h
    exact ⟨1,v,by rw [one_pow,pow_two,← hv,h,add_neg_cancel],one_ne_zero⟩
  obtain ⟨u,v,hu⟩ := finite_squares h2 b
  by_cases hz : u = 0
  · exact ⟨v,u,(add_comm _ _).trans hu,fun hv => h (by simpa [hz,hv] using hu.symm)⟩
  exact ⟨u,v,hu,hz⟩

/-- An inverse for the derivative only modulo J suffices at every step. -/
theorem square_correction {R : Type} [CommRing R] (J : Ideal R) {u c b : R}
    (h : u^2-b ∈ J) (hc : 2*u*c-1 ∈ J) (k : ℕ) :
    ∃ x : R, x-u ∈ J ∧ x^2-b ∈ J^k := by
  induction k with
  | zero => exact ⟨u,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,he⟩ := ih
    have hJ : x^2-b ∈ J := by
      rw [show x^2-b = (x+u)*(x-u) + (u^2-b) by ring]
      exact J.add_mem (J.mul_mem_left _ hx) h
    refine ⟨x-c*(x^2-b),?_,?_⟩
    · rw [sub_right_comm]
      exact J.sub_mem hx (J.mul_mem_left _ hJ)
    have ht : c^2*(x^2-b) - ((2*u*c-1) + 2*c*(x-u)) ∈ J :=
      J.sub_mem (J.mul_mem_left _ hJ) (J.add_mem hc (J.mul_mem_left _ hx))
    rw [show (x-c*(x^2-b))^2-b =
      (x^2-b)*(c^2*(x^2-b) - ((2*u*c-1) + 2*c*(x-u))) by ring, pow_succ]
    exact Ideal.mul_mem_mul he ht

end Density.Quat
