import EveryGenus37.OrderBudget
import EveryGenus37.Schedule
import EveryGenus37.TraceQuatCounts

open Finset Real NumberField Module
open scoped NumberField
namespace EveryGenus37
open Bounds Trace

/-- Index correction after imposing exactly the same number of sign pairs
in each profile. Their locations need not coincide. C absorbs every level
outside the active rational primes, including the detector. -/
theorem profile_ratio {k C J d : ℕ} {row bare U D : Fin k → ℕ}
    (ha : 2^J * d = C * ∏ i, row i)
    (hd : ∀ i, 2^J * D i = C * ((∏ j ∈ univ.erase i, row j) * bare i))
    (hf : ∀ i, row i = bare i * U i) (B : ℕ) :
    ∀ i, D i * B * U i = d * B := by
  intro i
  have h : D i * U i = d := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^J)
    rw [← mul_assoc,hd,ha,← prod_erase_mul _ row (mem_univ i),hf i]
    ring
  rw [mul_right_comm,h]

/-- Translate a cardinality estimate for the full product, with the
bad-prime and fixed detector costs included, into the anchor budget. -/
theorem profile_bound {n r B N d J : ℕ} {t : ℝ}
    (hn : 0 < n) (hb : 0 < B) (hd : 0 < d) (hN : 0 < N)
    (base : B ≤ 2^((orderBits r + 20)*n))
    (index : 2^J * d ≤ 2^(125*n)*N^3) (v : bits n N ≤ t + 201) :
    bits n (d * B : ℕ) ≤ 89/40 * (r : ℝ) + 1500 + 3 * (t+201) - (J : ℝ) / n := by
  have hcost : ((orderBits r : ℕ) : ℝ) ≤ 89/40 * r + 1330 := by
    unfold orderBits
    have h := Nat.cast_div_le (m := 89*r) (n := 40) (α := ℝ)
    push_cast at *
    linarith
  have hx : (2:ℝ)^J * ((d*B : ℕ) : ℝ) ≤
      2^((125+(orderBits r + 20))*n)*(N:ℝ)^3 := by
    have h := Nat.mul_le_mul index base
    rw [mul_assoc,mul_right_comm (2^(125*n)),← pow_add,← add_mul] at h
    exact_mod_cast h
  have hlog := log_le_log (by positivity) hx
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at hlog
  push_cast at hlog
  have hh := mul_le_mul_of_nonneg_right hcost (units hn).le
  have hv := mul_le_mul_of_nonneg_right v (units hn).le
  rw [units_cancel hn] at hv
  apply (mul_le_mul_iff_left₀ (units hn)).mp
  rw [units_cancel hn,sub_mul,← mul_assoc ((J:ℝ)/n),div_mul_cancel₀ _ (by positivity)]
  have hl := units hn
  rw [Nat.cast_mul d B]
  linarith only [hh,hv,hlog,hl]

end EveryGenus37
