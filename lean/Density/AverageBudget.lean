import Density.IdealTau
import Density.BoxPositions

open NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Average

theorem limit_bound {n : ℕ} (hn : 0 < n) : limit n ≤ 2^(6*n) := by
  have h : (2:ℝ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n from hn)
  rw [limit,pow_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem constants {n : ℕ} (hn : 0 < n) {T N H : ℝ} (ht : 0 ≤ T) (_hN : 0 ≤ N)
    (hh : 0 ≤ H) (ht' : T ≤ 2^(17000*n)) (hN' : N ≤ 2^(125001*n))
    (hh' : H ≤ 2^(100000*n)) :
    4*N*H^4*T*(limit n)^5*(4:ℝ)^n ≤ 2^(549980*n) := by
  have hl := limit_pos n
  calc
    _ ≤ 2^2*2^(125001*n)*(2^(100000*n))^4*2^(17000*n)*(2^(6*n))^5*((2:ℝ)^2)^n := by
      have := limit_bound hn
      rw [show (4:ℝ) = 2^2 by norm_num]
      gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem budget {n : ℕ} (hn : 0 < n) {D N T S X : ℝ} (hd : 0 < D) (hN : 0 ≤ N)
    (ht : 0 ≤ T) (hx : 0 ≤ X) (hd' : D^2 ≤ 2^(C*n))
    (hN' : N ≤ 2^n*D) (ht' : T^8 ≤ 2^(10240*n) * (2^n*N))
    (hs : (root D)^20*S ≤ T*limit n^5*(4*X)^n) :
    4*N*(D^2)^2*S ≤ 2^(549980*n)*X^n := by
  have h1 : D ≤ 2^(125000*n) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [← pow_mul,show 125000*n*2 = C*n by unfold C; omega]
    exact hd'
  have h2 : N ≤ 2^(125001*n) := by
    refine hN'.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_)
    rw [← pow_add,show n+125000*n = 125001*n by omega]
  have h3 : T ≤ 2^(17000*n) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    refine ht'.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)).trans ?_)
    rw [← pow_add,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let H := (root D)^20
  have hp : 0 < H := pow_pos (root_pos hd) _
  have he : H^5 = D^4 := by
    rw [show H = _ from rfl,← pow_mul,show 20*5 = (25:ℕ)*4 by decide,pow_mul,root_pow hd.le]
  have h4 : H ≤ 2^(100000*n) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [he,← pow_mul,show 100000*n*5 = 125000*n*4 by omega,pow_mul]
    exact pow_le_pow_left₀ hd.le h1 _
  calc
    _ = 4*N*H^4*(H*S) := by rw [show (D^2)^2 = H^5 by rw [he]; ring]; ring
    _ ≤ 4*N*H^4*(T*limit n^5*(4*X)^n) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4*N*H^4*T*limit n^5*4^n * X^n := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (constants hn ht hN hp.le h3 h2 h4) (by positivity)

end Density.Average
