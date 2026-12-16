import Density.Bump

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
namespace Balance
namespace Window
variable (p : Window K)

theorem tent_diff (d e : logSpace K) : p.tent d ≤ p.tent e + ‖d-e‖ := by
  have h1 : p.R-‖e‖ ≤ p.tent e := le_max_right _ _
  exact max_le (add_nonneg (p.tent_pos _) (norm_nonneg _)) (by
    linarith [norm_sub_norm_le e d,norm_sub_rev e d])

theorem den_diff (d e : logSpace K) :
    p.den d ≤ p.den e + p.pool.card * ‖d-e‖ := by
  calc
    p.den d = ∑ u ∈ p.live d, p.tent (d + shift u) := (p.live_sum d).tsum_eq
    _ ≤ ∑ u ∈ p.live d, (p.tent (e + shift u) + ‖d-e‖) := by
      apply sum_le_sum
      intro u _
      simpa only [add_sub_add_right_eq_sub] using p.tent_diff (d+shift u) (e+shift u)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add ((p.live_sum e).summable.sum_le_tsum _ (fun _ _ => p.tent_pos _))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (norm_nonneg _))

theorem mass_mul (d : logSpace K) : p.mass d * p.den d = p.tent d :=
  div_mul_cancel₀ _ (p.den_pos _).ne'

theorem mass_diff (d e : logSpace K) :
    p.mass d - p.mass e ≤ (1 + p.pool.card) * ‖d-e‖ := by
  have ht := mul_le_mul_of_nonneg_left (p.den_diff e d) (p.mass_pos e)
  rw [p.mass_mul,norm_sub_rev e d] at ht
  have hd := mul_le_mul_of_nonneg_right (p.mass_one e)
    (show 0 ≤ (p.pool.card : ℝ) * ‖d-e‖ by positivity)
  apply le_of_mul_le_mul_right _ (p.den_pos d)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (p.den_one d))
  rw [sub_mul,p.mass_mul]
  linarith [p.tent_diff d e]

theorem mass_lower {d : logSpace K} (h : p.mass d ≠ 0) :
    1 ≤ p.larger.mass d * (p.larger.pool.card * p.larger.R) := by
  have ht : ‖d‖ ≤ p.R := p.tent_support fun e => h (by rw [mass,e,zero_div])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.larger.den_upper d) (p.larger.mass_pos d))
  rw [p.larger.mass_mul]
  exact le_max_of_le_right (by change 1 ≤ p.R + 1 - ‖d‖; linarith)

def weight [IsTotallyReal K] : OrbitWeight K where
  ρ x := if x = 0 then 0 else p.mass (D x)
  zero := ite_eq_left rfl
  pos x := by split <;> [exact le_rfl; exact p.mass_pos _]
  orbit x hx := by
    refine (p.mass_sum (D x)).congr_fun fun u => ?_
    rw [ite_eq_right (mul_ne_zero hx u.ne_zero),D_mul hx]

end Window
end Balance
end Density.Norms
