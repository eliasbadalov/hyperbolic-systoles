import Density.QZeroBound
import Density.Residues

open NumberField Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

theorem fraction_four (q k : ℝ) (hq : 0 < q) (hk : 1 ≤ k) (hl : q ≤ k+2) :
    q ≤ k * (1 + 1/q)^4 := by
  have hq4 : 0 < q^4 := by positivity
  rw [show 1+1/q = (q+1)/q by field_simp,div_pow,← mul_div_assoc,
    le_div_iff₀ hq4]
  rcases le_total q 3 with h | h
  · have he : q ≤ 3 := h
    have hb : 4*q ≤ 3*(q+1) := by linarith
    have hp := pow_le_pow_left₀ (by positivity) hb 4
    have hq' : q ≤ 3*k := by linarith
    nlinarith only [hp,mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ k),
      mul_le_mul_of_nonneg_right hq' hq4.le,mul_pos (by linarith : 0 < k) hq4]
  · obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le h
    have he : (3+u)*((3+u)^4) ≤ (3+u-2)*(3+u+1)^4 := by
      have hd : (3+u-2)*(3+u+1)^4 - (3+u)*((3+u)^4) =
          2*u^4+22*u^3+82*u^2+107*u+13 := by ring
      exact sub_nonneg.mp (hd.symm ▸ (by positivity : (0:ℝ) ≤ 2*u^4+22*u^3+82*u^2+107*u+13))
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

abbrev Allowed {R : Type} [CommRing R] (c : R) := {x : R // x^2+c ≠ 0}

theorem fraction_field {R : Type} [Field R] [Finite R] (c : R) :
    (Nat.card R:ℝ) ≤ (Nat.card (Allowed c):ℝ) * (1 + 1/(Nat.card R:ℝ))^4 := by
  let := Fintype.ofFinite R
  have hgood : Nonempty (Allowed c) := by
    by_cases h : c = 0
    · exact ⟨1,by simp [h]⟩
    · exact ⟨0,by simpa⟩
  have hbad : (univ.filter (fun x : R => x^2+c = 0)).card ≤ 2 := by
    by_cases h : ∃ r : R, r^2+c = 0
    · obtain ⟨r,hr⟩ := h
      refine (card_le_card (t := {r,-r}) ?_).trans (card_le_two)
      intro x hx
      have he := (mem_filter.mp hx).2
      rw [mem_insert,mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel (he.trans hr.symm))
    · rw [filter_false_of_mem (fun x _ hx => h ⟨x,hx⟩),card_empty]
      decide
  apply fraction_four _ _ (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)
  have he := card_filter_add_card_filter_not (s := univ) (fun x : R => x^2+c = 0)
  rw [card_univ] at he
  unfold Allowed
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← he]
  exact_mod_cast ((Nat.add_le_add_right hbad _).trans_eq (Nat.add_comm _ _))

end Density.Quat
