import Density.Window

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
namespace Balance
namespace Window
variable (p : Window K)

def tent (d : logSpace K) := max 0 (p.R - ‖d‖)
def den (d : logSpace K) := ∑' u : (𝓞 K)ˣ, p.tent (d + shift u)
def mass (d : logSpace K) := p.tent d / p.den d

theorem tent_pos (d : logSpace K) : 0 ≤ p.tent d := le_max_left _ _

theorem tent_le (d : logSpace K) : p.tent d ≤ p.R :=
  max_le p.pos.le (sub_le_self _ (norm_nonneg _))

theorem tent_support {d : logSpace K} (h : p.tent d ≠ 0) : ‖d‖ ≤ p.R := by
  by_contra! hn
  exact h (max_eq_left (sub_nonpos.mpr hn.le))

theorem live_sum (d : logSpace K) :
    HasSum (fun u : (𝓞 K)ˣ => p.tent (d + shift u))
      (∑ u ∈ p.live d, p.tent (d + shift u)) := by
  apply hasSum_sum_of_ne_finset_zero
  intro u hu
  exact Classical.byContradiction fun h => hu (p.live_mem u (p.tent_support h))

theorem den_ge (d : logSpace K) (u : (𝓞 K)ˣ) : p.tent (d + shift u) ≤ p.den d :=
  (p.live_sum d).summable.le_tsum u (fun _ _ => p.tent_pos _)

theorem den_one (d : logSpace K) : 1 ≤ p.den d := by
  obtain ⟨u,h⟩ := p.cover d
  exact (le_max_of_le_right (show 1 ≤ p.R - ‖d + shift u‖ by linarith)).trans (p.den_ge d u)

theorem den_pos (d : logSpace K) : 0 < p.den d := zero_lt_one.trans_le (p.den_one d)

theorem den_shift (d : logSpace K) (u : (𝓞 K)ˣ) : p.den (d + shift u) = p.den d := by
  refine Eq.trans ?_ ((Equiv.mulLeft u).tsum_eq (fun v => p.tent (d + shift v)))
  apply tsum_congr
  intro v
  change p.tent (d + shift u + shift v) = p.tent (d + shift (u*v))
  rw [shift_mul,add_assoc]

theorem den_upper (d : logSpace K) : p.den d ≤ p.pool.card * p.R := by
  rw [den,(p.live_sum d).tsum_eq]
  have h := sum_le_card_nsmul (p.live d) (fun u => p.tent (d + shift u)) p.R
    (fun _ _ => p.tent_le _)
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) p.pos.le)

theorem mass_pos (d : logSpace K) : 0 ≤ p.mass d :=
  div_nonneg (p.tent_pos _) (p.den_pos _).le

theorem mass_one (d : logSpace K) : p.mass d ≤ 1 := by
  rw [mass,div_le_iff₀ (p.den_pos _),one_mul]
  have h := p.den_ge d 1
  simpa [shift] using h

theorem mass_sum (d : logSpace K) : HasSum (fun u : (𝓞 K)ˣ => p.mass (d + shift u)) 1 := by
  have h := (p.live_sum d).summable.hasSum.div_const (p.den d)
  change HasSum _ (p.den d / p.den d) at h
  rw [div_self (p.den_pos _).ne'] at h
  simp only [mass,den_shift]
  exact h

end Window
end Balance
end Density.Norms
