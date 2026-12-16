import Density.Decay
import Density.LogShift
import Density.TiltMajor

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
namespace Balance
variable [IsTotallyReal K]

namespace Window
variable (p : Window K)

theorem move_bound {x : 𝓞 K} (hx : x ≠ 0) (hd : ‖D x‖ ≤ p.R) (t : 𝓞 K)
    {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) :
    p.weight.value s x - p.weight.value s (x+t) ≤
      p.constant * scale t p.R * decay (exponent K) x := by
  let r := scale t p.R * Real.exp (-mean x)
  have hr : 0 ≤ r := mul_nonneg (scale_pos _ _) (Real.exp_pos _).le
  have hc : 0 ≤ p.constant := le_trans (by norm_num) p.constant_two
  have he : p.constant * scale t p.R * decay (exponent K) x = p.constant * r * decay 1 x := by
    rw [decay_extra]
    unfold r
    ring
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (decay_le hs hx) (mul_nonneg hc hr))
  by_cases hsmall : r < 1/2
  · have h (v : InfinitePlace K) := log_close (vpos hx v) hr hsmall (change_rel hx hd t v)
    have hy : x + t ≠ 0 := by
      intro hz
      have hp := (h w₀).1
      rw [hz] at hp
      simp at hp
    obtain ⟨h₁,h₂⟩ := log_control hx hy hr (fun v => (h v).2)
    exact p.small_move hx hy hs hs' hr h₁ h₂
  refine (sub_le_self _ (p.weight.value_pos s (x+t))).trans ?_
  rw [p.value_eq s hx]
  exact mul_le_mul_of_nonneg_right ((p.mass_one _).trans
    (by nlinarith [p.constant_two])) (decay_pos _ _).le

def cost (t : 𝓞 K) := p.constant * scale t p.R * (p.larger.pool.card * p.larger.R)

omit [IsTotallyReal K] in
theorem cost_pos (t : 𝓞 K) : 0 ≤ p.cost t :=
  mul_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans p.constant_two) (scale_pos _ _))
    (mul_nonneg (Nat.cast_nonneg _) p.larger.pos.le)

theorem major_each (x t : 𝓞 K) {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) :
    p.weight.value s x - p.weight.value s (x+t) ≤
      p.cost t * p.larger.weight.value (exponent K) x := by
  have hn := mul_nonneg (p.cost_pos t) (p.larger.weight.value_pos (exponent K) x)
  by_cases hx : x = 0
  · rw [hx,p.weight.value_zero,zero_sub]
    exact (neg_nonpos.mpr (p.weight.value_pos _ _)).trans (hx ▸ hn)
  by_cases hm : p.mass (D x) = 0
  · rw [p.value_eq s hx,hm,zero_mul,zero_sub]
    exact (neg_nonpos.mpr (p.weight.value_pos _ _)).trans hn
  have hd := p.tent_support (d := D x) (fun h => hm (by rw [mass,h,zero_div]))
  apply (p.move_bound hx hd t hs hs').trans
  have hc : 0 ≤ p.constant := le_trans (by norm_num) p.constant_two
  rw [p.larger.value_eq _ hx,cost]
  convert le_mul_of_one_le_right (mul_nonneg (mul_nonneg hc (scale_pos t p.R))
    (decay_pos (exponent K) x).le) (p.mass_lower hm) using 1
  ring

theorem major : Major p.weight := by
  intro t
  refine ⟨fun x => p.cost t * p.larger.weight.value (exponent K) x,
    (p.larger.weight.total (exponent_gt K)).summable.mul_left _,?_,?_⟩
  · exact fun x => mul_nonneg (p.cost_pos _) (p.larger.weight.value_pos _ x)
  exact fun _ hs hs' x => p.major_each x t hs hs'

end Window

theorem major_input : MajorInput := by
  intro K kf kn kt
  obtain ⟨p⟩ := window_exists K
  exact ⟨p.weight,p.major⟩

end Balance
end Density.Norms
