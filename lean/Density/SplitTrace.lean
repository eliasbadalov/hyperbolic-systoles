import Mathlib.RingTheory.Trace.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Finset
namespace Density

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The multiplication matrix in a split algebra is diagonal. This works
even over a nonreduced base, in particular modulo a square. -/
theorem split_trace (x : ι → R) : Algebra.trace R (ι → R) x = ∑ i, x i := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun R ι), Matrix.trace]
  simp [Algebra.leftMulMatrix_eq_repr_mul, Pi.basisFun_apply]

/-- S indexes precisely the negative pairs. The Bool argument selects a
child, not a sign. It is constant throughout a child's sum. -/
def deposits (S : Finset ι) (a : R) (b : Bool) (i : ι) : R :=
  if i ∈ S then (if b then a else -a) else 0

theorem child_trace (S : Finset ι) (a : R) (b : Bool) :
    Algebra.trace R (ι → R) (deposits S a b) = S.card * (if b then a else -a) := by
  rw [split_trace]
  simp [deposits, nsmul_eq_mul]

theorem parent_cancel (S : Finset ι) (a : R) :
    Algebra.trace R (Bool × ι → R) (fun x => deposits S a x.1 x.2) = 0 := by
  rw [split_trace, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [deposits]

theorem sign_deposits (u : R) (hu : u ^ 2 = -1) :
    (-4 : R) * 1 ^ 2 = -4 ∧ (-4 : R) * u ^ 2 = 4 := by
  rw [hu]
  simp

theorem unit_mod_square {p a : ℕ} [CharP R (p ^ 2)] (hp : p.Prime) (ha : ¬ p ∣ a) :
    IsUnit (a : R) := by
  have h : IsUnit (a : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr ha
  simpa only [map_natCast] using h.map (ZMod.castHom (dvd_refl (p ^ 2)) R)

/-- No coprimality condition on the count. Only the coefficient must
be a unit. Both choices of child work. -/
theorem detect_child {p d j : ℕ} [CharP R (p ^ 2)]
    (hp : p.Prime) (hodd : 2 < p) (hd : ¬ p ∣ d)
    (hn : Fintype.card ι = 2 ^ j) (hj : 2 ^ j < p ^ 2)
    (S : Finset ι) (hs : S.Nonempty) (b : Bool) :
    (d : R) ^ 2 * Algebra.trace R (ι → R) (deposits S 4 b) ≠ 0 := by
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hodd
  have h4 : IsUnit (4 : R) := by
    have h := unit_mod_square (R := R) hp (hp.not_dvd_mul h2 h2)
    norm_num at h
    exact h
  have hb : IsUnit (if b then (4 : R) else -4) := by
    cases b
    · exact h4.neg
    · exact h4
  have hc : S.card < p ^ 2 := (S.card_le_univ.trans_eq hn).trans_lt hj
  rw [child_trace, ne_eq, ((unit_mod_square (R := R) hp hd).pow 2).mul_right_eq_zero,
    hb.mul_left_eq_zero, CharP.cast_eq_zero_iff R (p ^ 2)]
  exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr hs) hc

/-- The squared divisibility comes from the determinant-one equation
in any split order, including repeated level factors. -/
theorem local_trace_depth (a b c d η t : R) (hη : η ^ 2 = 1)
    (h : (η + t*a) * (η + t*d) - (t*b) * (t*c) = 1) :
    (η + t*a) + (η + t*d) - 2*η = -η * t^2 * (a*d - b*c) := by
  linear_combination η * h - (η + t*a + t*d) * hη

end Density
