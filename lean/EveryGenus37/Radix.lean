import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EveryGenus37

/-- Solve a unit congruence using the positive representatives 1,...,m.
In particular the digit for residue zero is m, including when m = 1. -/
theorem unit_digit {m b : ℕ} (hm : 0 < m) (cop : Nat.Coprime b m) (x : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ d * b ≡ x [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  let z := (x : ZMod m) * (b : ZMod m)⁻¹
  have hz := z.val_lt
  have h : z.val * b ≡ x [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold z
    rw [mul_assoc,mul_comm _ (b : ZMod m),ZMod.coe_mul_inv_eq_one b cop,mul_one]
  by_cases he : z.val = 0
  · rw [he,zero_mul] at h
    exact ⟨m,hm,le_rfl,(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m b)).trans h⟩
  exact ⟨z.val,by omega,hz.le,h⟩

/-- Every successive radix is a divisor of the deletion ratio. -/
theorem radix_dvd {m b U : ℕ} (hm : 0 < m) (hd : m ∣ b * U) :
    m / m.gcd b ∣ U := by
  have hp := Nat.gcd_pos_of_pos_left b hm
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hp).mp
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left m b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right m b)]
  exact hd

theorem gcd_digit {m b U x : ℕ} (hm : 0 < m) (hd : m ∣ b * U)
    (hu : 0 < U) (hx : m.gcd b ∣ x) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m / m.gcd b ∧ d ≤ U ∧ d*b ≡ x [MOD m] := by
  have hp := Nat.gcd_pos_of_pos_left b hm
  have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left m b)
  have hm' : 0 < m / m.gcd b := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m b)) hp
  obtain ⟨d,hdp,hdu,cong⟩ := unit_digit hm' (Nat.coprime_div_gcd_div_gcd hp).symm (x / m.gcd b)
  have hc := cong.mul_left' (m.gcd b)
  rw [hmul,mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right m b),
    Nat.mul_div_cancel' hx] at hc
  exact ⟨d,hdp,hdu,hdu.trans (Nat.le_of_dvd hu (radix_dvd hm hd)),hc⟩

/-- The recursion removes the first row and solves the tail modulo the
new gcd. Only after that reduction is the first positive degree fixed. -/
theorem backward {k A m x : ℕ} (B U : Fin k → ℕ) (hm : 0 < m)
    (hmA : m ∣ A) (ha : 0 < A) (factor : ∀ i, B i * U i = A)
    (budget : k * A ≤ x)
    (compat : ∀ h : ℕ, h ∣ m → (∀ i, h ∣ B i) → h ∣ x) :
    ∃ d : Fin k → ℕ, (∀ i, 0 < d i ∧ d i ≤ U i) ∧
      (∑ i, d i * B i) ≤ k * A ∧ ∃ q : ℕ, x = (∑ i, d i * B i) + m*q := by
  induction k generalizing m with
  | zero =>
    obtain ⟨q,hq⟩ := compat m (dvd_refl _) (fun i => Fin.elim0 i)
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp,q,by simpa using hq⟩
  | succ k ih =>
    rw [Nat.succ_mul] at budget
    have hp := Nat.gcd_pos_of_pos_left (B 0) hm
    have hb : ∀ h : ℕ, h ∣ m.gcd (B 0) → (∀ i : Fin k, h ∣ B i.succ) → h ∣ x := by
      intro h hh htail
      refine compat h (hh.trans (Nat.gcd_dvd_left _ _)) ?_
      intro i
      cases i using Fin.cases with
      | zero => exact hh.trans (Nat.gcd_dvd_right _ _)
      | succ j => exact htail j
    obtain ⟨v,hv,hcost,q,hq⟩ := ih (fun i => B i.succ) (fun i => U i.succ)
      hp ((Nat.gcd_dvd_left _ _).trans hmA) (fun i => factor i.succ) (by omega) hb
    have hd : m ∣ B 0 * U 0 := (factor 0).symm ▸ hmA
    have hu : 0 < U 0 := Nat.pos_of_ne_zero (by
      intro hz
      have he := factor 0
      rw [hz,mul_zero] at he
      omega)
    obtain ⟨a,ha',_,hau,hc⟩ := gcd_digit hm hd hu (dvd_mul_right (m.gcd (B 0)) q)
    have hprice : a * B 0 ≤ A := by
      rw [mul_comm,← factor 0]
      exact Nat.mul_le_mul_left _ hau
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show a * B 0 ≤ m.gcd (B 0) * q by omega)).mp hc
    refine ⟨Fin.cons a v,?_,?_,j,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨ha',hau⟩
      | succ i => exact hv i
    · rw [Fin.sum_univ_succ,Nat.succ_mul]
      simp only [Fin.cons_zero,Fin.cons_succ]
      omega
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      omega

end EveryGenus37
