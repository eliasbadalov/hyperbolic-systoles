import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Transfer

/-- Cancel a unit modulo P, using a strictly positive digit. -/
theorem positive_digit {P u : ℕ} (hP : 0 < P) (hu : Nat.Coprime u P) (x : ℕ) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 2 * P ∧ a * u ≡ x [MOD P] := by
  let : NeZero P := ⟨hP.ne'⟩
  let z := (x : ZMod P) * (u : ZMod P)⁻¹
  have hz := z.val_lt
  refine ⟨z.val + P,by omega,by omega,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_zmod_val]
  unfold z
  rw [mul_assoc,mul_comm _ (u : ZMod P),ZMod.coe_mul_inv_eq_one u hu,mul_one]

/-- A ladder of integer weights ending at P^m. At every previous
rung the cofactor need only be coprime to P. The cost bound is linear
in the sum of weights, even if the first and last weights are enormous. -/
theorem ladder {P : ℕ} (hP : 0 < P) (m : ℕ) (u : Fin (m+1) → ℕ)
    (hlast : u (Fin.last m) = 1) (hu : ∀ i, Nat.Coprime (u i) P)
    (x : ℕ) (hx : 2 * P * (∑ i, P^i.val * u i) ≤ x) :
    ∃ a : Fin (m+1) → ℕ, (∀ i, 0 < a i) ∧
      x = ∑ i, a i * (P^i.val * u i) := by
  induction m generalizing x with
  | zero =>
    change u 0 = 1 at hlast
    rw [Fin.sum_univ_succ] at hx
    simp [hlast] at hx
    refine ⟨fun _ => x, fun _ => (show 0 < x by omega), ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hlast]
  | succ m ih =>
    let v : Fin (m+1) → ℕ := fun i => u i.succ
    obtain ⟨d,hd,hb,he⟩ := positive_digit hP (hu 0) x
    have hs : (∑ i, P^i.val * u i) = u 0 + P * (∑ i, P^i.val * v i) := by
      rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ,pow_succ,v]
      ring
    rw [hs] at hx
    have hdx : d * u 0 + P * (2 * P * ∑ i, P^i.val * v i) ≤ x := by
      apply le_trans _ hx
      nlinarith [Nat.mul_le_mul_right (u 0) hb]
    obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' (show d * u 0 ≤ x by omega)).mp he
    have hxy : x = d * u 0 + P * y := by omega
    have hy' : 2 * P * (∑ i, P^i.val * v i) ≤ y := by
      apply Nat.le_of_mul_le_mul_left _ hP
      omega
    obtain ⟨a,ha,hya⟩ := ih v hlast (fun i => hu i.succ) y hy'
    refine ⟨Fin.cons d a,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hd
      | succ i => exact ha i
    rw [Fin.sum_univ_succ,hxy,hya,Fin.cons_zero,Fin.val_zero,pow_zero,one_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.cons_succ,Fin.val_succ,pow_succ,v]
    ring

/-- The remaining handles have a bounded expansion in the degrees of
the available covers. Leading zeroes keep the number of slots fixed. -/
theorem handle_digits {P : ℕ} (hP : 0 < P) (k z : ℕ) (hz : z < P^k) :
    ∃ b : Fin k → ℕ, (∀ i, b i < P) ∧ z = ∑ i, b i * P^i.val := by
  induction k generalizing z with
  | zero =>
    simp only [pow_zero] at hz
    exact ⟨Fin.elim0,fun i => i.elim0,by simp [show z = 0 by omega]⟩
  | succ k ih =>
    rw [pow_succ] at hz
    obtain ⟨b,hb,he⟩ := ih (z/P) ((Nat.div_lt_iff_lt_mul hP).mpr hz)
    refine ⟨Fin.cons (z%P) b,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact Nat.mod_lt _ hP
      | succ i => exact hb i
    rw [Fin.sum_univ_succ,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one]
    refine (Nat.mod_add_div z P).symm.trans ?_
    rw [he,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.cons_succ,Fin.val_succ,pow_succ]
    ring

end Transfer
