import Transfer.Radix
import Mathlib.Data.Nat.Log

namespace Transfer

def radix (n : ℕ) := 3^(3*n)
def padding {m : ℕ} (i : Fin (m+1)) :=
  if i.val = m then 0 else (Nat.log 5 (3^(m-i.val))).succ
def cofactor (n : ℕ) {m : ℕ} (i : Fin (m+1)) := (5^(3*n))^(padding i)

theorem last_cofactor (m n : ℕ) : cofactor n (Fin.last m) = 1 := by
  simp [cofactor,padding]

theorem coprime_cofactor {m : ℕ} (n : ℕ) (i : Fin (m+1)) :
    Nat.Coprime (cofactor n i) (radix n) :=
  (((show Nat.Coprime 5 3 by decide).pow_left _).pow_left _).pow_right _

theorem padding_bounds {m : ℕ} (i : Fin (m+1)) :
    3^m ≤ 3^i.val * 5^padding i ∧ 3^i.val * 5^padding i ≤ 5 * 3^m := by
  by_cases h : i.val = m
  · rw [padding,ite_eq_left h,h,pow_zero,mul_one]
    omega
  rw [padding,ite_eq_right h]
  have he : 3^i.val * 3^(m-i.val) = 3^m := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  constructor
  · exact he.ge.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 5) _).le)
  · rw [pow_succ,← mul_assoc,mul_comm _ 5]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 5 (by positivity : 3^(m-i.val) ≠ 0))).trans he.le

theorem weight_bounds {m : ℕ} (n : ℕ) (i : Fin (m+1)) :
    radix n ^ m ≤ radix n ^ i.val * cofactor n i ∧
    radix n ^ i.val * cofactor n i ≤ 5^(3*n) * radix n ^ m := by
  have he (a b c : ℕ) : (a^b)^c = (a^c)^b := by rw [← pow_mul,← pow_mul,mul_comm b]
  unfold cofactor radix
  rw [he 3 _ m,he 3 _ i.val,he 5 _ (padding i),← mul_pow,← mul_pow]
  exact ⟨Nat.pow_le_pow_left (padding_bounds i).1 _,Nat.pow_le_pow_left (padding_bounds i).2 _⟩

theorem weight_sum (m n : ℕ) :
    (∑ i : Fin (m+1), radix n ^ i.val * cofactor n i) ≤
      (m+1) * (5^(3*n) * radix n ^ m) := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (weight_bounds n i).2)).trans ?_
  simp

end Transfer
