import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

open scoped MatrixGroups
open Matrix
namespace Density

variable (R : Type*) [CommRing R] [Finite R]

/-- The full finite determinant-one group. Neither bound needs the
ring to be local, reduced, or a field. -/
theorem order_lower : Nat.card R ^ 2 ≤ Nat.card SL(2,R) := by
  let f : R × R → SL(2,R) := fun x =>
    ⟨!![1, x.1; x.2, 1+x.1*x.2], by simp [det_fin_two]⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Prod.ext (congrArg (fun g : SL(2,R) => g 0 1) h)
      (congrArg (fun g : SL(2,R) => g 1 0) h)
  simpa only [Nat.card_prod, pow_two] using Nat.card_le_card_of_injective f hi

omit [Finite R] in
private theorem recover {a b c d u v : R} (h : a*d - b*c = 1) (h₀ : a*v - u*c = 1) :
    b = u + a * (v*b - u*d) ∧ d = v + c * (v*b - u*d) := by
  constructor
  · linear_combination u*h - b*h₀
  · linear_combination v*h - d*h₀

theorem order_upper : Nat.card SL(2,R) ≤ Nat.card R ^ 3 := by
  classical
  let col (g : SL(2,R)) := (g 0 0, g 1 0)
  let ref := Function.invFun col
  let k (g : SL(2,R)) := (ref (col g)) 1 1 * g 0 1 - (ref (col g)) 0 1 * g 1 1
  let enc (g : SL(2,R)) := (col g, k g)
  have inverse (g : SL(2,R)) :
      g 0 1 = (ref (col g)) 0 1 + (col g).1 * k g ∧
      g 1 1 = (ref (col g)) 1 1 + (col g).2 * k g := by
    have he : col (ref (col g)) = col g := Function.invFun_eq ⟨g, rfl⟩
    have hd (m : SL(2,R)) : (col m).1 * m 1 1 - m 0 1 * (col m).2 = 1 := by
      simpa only [det_fin_two] using m.det_coe
    have h := hd (ref (col g))
    rw [he] at h
    exact recover R (hd g) h
  have hi : Function.Injective enc := by
    intro g h he
    have hc : col g = col h := congrArg Prod.fst he
    have hk : k g = k h := congrArg Prod.snd he
    have hg := inverse g
    rw [hc, hk] at hg
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact congrArg Prod.fst hc
    · exact hg.1.trans (inverse h).1.symm
    · exact congrArg Prod.snd hc
    · exact hg.2.trans (inverse h).2.symm
  simpa only [Nat.card_prod, pow_succ, pow_zero, one_mul] using
    Nat.card_le_card_of_injective enc hi

omit [Finite R] in
/-- The exact signed index when reduction is onto. -/
theorem signed_index {G : Type*} [Group G] (f : G →* SL(2,R))
    (hf : Function.Surjective f) (S : Subgroup SL(2,R))
    (h : ℕ) (hs : Nat.card S = 2^h) :
    (S.comap f).index * 2^h = Nat.card SL(2,R) := by
  rw [S.index_comap_of_surjective hf, ← hs, S.index_mul_card]

end Density
