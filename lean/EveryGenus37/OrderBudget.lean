import Density.AverageBudget
import Density.ArithmeticArea

open Density Density.Average NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace EveryGenus37

/-- A bound for the explicit integral order, before the final mass comparison. -/
def orderBits (r : ℕ) := 89 * r / 40 + 1330

theorem cost_bound {r n : ℕ} (hn : 0 < n) {D N T S X : ℝ} (hd : 0 < D) (hN : 0 ≤ N)
    (ht : 0 ≤ T) (hx : 0 ≤ X) (hd' : D^2 ≤ 2^(r*n))
    (hN' : N ≤ 2^n*D) (ht' : T^8 ≤ 2^(10240*n) * (2^n*N))
    (hs : (root D)^20*S ≤ T*limit n^5*(4*X)^n) :
    4*N*(D^2)^2*S ≤ 2^(orderBits r*n)*X^n := by
  let H := (root D)^20
  have hp : 0 < H := pow_pos (root_pos hd) _
  have he : H^5 = D^4 := by
    unfold H
    rw [← pow_mul,show 20*5 = (25:ℕ)*4 by decide,pow_mul,root_pow hd.le]
  have h1 : D ≤ 2^((r/2+1)*n) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [← pow_mul,mul_right_comm _ n]
    exact hd'.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega)))
  have h2 : N ≤ 2^((r/2+2)*n) := by
    refine hN'.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_)
    rw [← pow_add,show n+(r/2+1)*n = (r/2+2)*n by ring]
  have h3 : T ≤ 2^((1282+r/16)*n) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    refine ht'.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)).trans ?_)
    rw [← pow_add,← pow_add,← pow_mul,mul_right_comm (1282+r/16) n,
      show 10240*n+(n+(r/2+2)*n) = (10240+1+(r/2+2))*n by ring]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega))
  have h4 : H ≤ 2^((2*r/5+1)*n) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [he,← pow_mul,show D^4 = (D^2)^2 by ring,mul_right_comm _ n]
    refine (pow_le_pow_left₀ (by positivity) hd' 2).trans ?_
    rw [← pow_mul,mul_right_comm r n]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega))
  have c : 4*N*H^4*T*limit n^5*4^n ≤ 2^(orderBits r*n) := by
    have hl := limit_pos n
    have hl' := limit_bound hn
    calc
      _ ≤ 2^2*2^((r/2+2)*n)*(2^((2*r/5+1)*n))^4*2^((1282+r/16)*n)*
          (2^(6*n))^5*((2:ℝ)^2)^n := by
        rw [show (4:ℝ) = 2^2 by norm_num]
        gcongr
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        have h : r/2+2 + (2*r/5+1)*4 + (1282+r/16) + 6*5 + 2 + 2 ≤ orderBits r := by
          unfold orderBits
          omega
        have := Nat.mul_le_mul_right n h
        refine le_trans ?_ this
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        ring_nf
        omega
  calc
    _ = 4*N*H^4*(H*S) := by rw [show (D^2)^2 = H^5 by rw [he]; ring]; ring
    _ ≤ 4*N*H^4*(T*limit n^5*(4*X)^n) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4*N*H^4*T*limit n^5*4^n * X^n := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)

end EveryGenus37
