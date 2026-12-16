import Density.MassLip

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
namespace Balance

def decay (s : ℝ) (x : 𝓞 K) := Real.exp (-(Real.log (size x) * s))

theorem decay_pos (s : ℝ) (x : 𝓞 K) : 0 < decay s x := Real.exp_pos _

theorem decay_le {s : ℝ} (hs : 1 < s) {x : 𝓞 K} (hx : x ≠ 0) :
    decay s x ≤ decay 1 x := by
  unfold decay
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs.le
    (Real.log_nonneg (size_one hx))))

def exponent (K : Type) [Field K] [NumberField K] := 1 + (n K)⁻¹

theorem exponent_gt (K : Type) [Field K] [NumberField K] : 1 < exponent K := by
  have := n_pos K
  unfold exponent
  exact lt_add_of_pos_right _ (by positivity)

theorem decay_extra (x : 𝓞 K) :
    decay (exponent K) x = decay 1 x * Real.exp (-mean x) := by
  unfold decay mean exponent
  rw [← Real.exp_add]
  congr 1
  ring

theorem decay_change {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) {x y : 𝓞 K} {r : ℝ}
    (h : |Real.log (size x) - Real.log (size y)| ≤ n K * (2*r)) :
    decay s x - decay s y ≤ (4*n K*r) * decay s x := by
  have h1 := (abs_le.mp h).1
  have h2 : 0 ≤ n K * (2*r) := (abs_nonneg _).trans h
  let b := (Real.log (size x) - Real.log (size y))*s
  have hb : -(4*n K*r) ≤ b := by unfold b; nlinarith
  have he : decay s y = Real.exp b * decay s x := by
    unfold decay b
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,← one_sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp b]) (decay_pos _ _).le

namespace Window
variable (p : Window K) [IsTotallyReal K]

theorem value_eq (s : ℝ) {x : 𝓞 K} (hx : x ≠ 0) :
    p.weight.value s x = p.mass (D x) * decay s x := by
  change (if x = 0 then 0 else p.mass (D x)) * (size x)^(-s) = _
  rw [ite_eq_right hx,Real.rpow_def_of_pos (zero_lt_one.trans_le (size_one hx)),mul_neg]
  rfl

def constant := 4 * (1 + (p.pool.card:ℝ)) + 4*n K

omit [IsTotallyReal K] in
theorem constant_two : 2 ≤ p.constant := by
  unfold constant
  linarith [n_pos K, Nat.cast_nonneg (α := ℝ) p.pool.card]

theorem small_move {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) {r : ℝ} (hr : 0 ≤ r)
    (h : |Real.log (size x) - Real.log (size y)| ≤ n K * (2*r)) (hd : ‖D x - D y‖ ≤ 4*r) :
    p.weight.value s x - p.weight.value s y ≤ p.constant * r * decay s x := by
  rw [p.value_eq s hx,p.value_eq s hy]
  have h1 := (p.mass_diff (D x) (D y)).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have h2 := mul_le_mul_of_nonneg_right h1 (decay_pos s x).le
  have h3 := mul_le_mul_of_nonneg_left (decay_change hs hs' h) (p.mass_pos (D y))
  have hn := n_pos K
  have hx' := decay_pos s x
  have h4 := mul_le_mul_of_nonneg_right (p.mass_one (D y))
    (show 0 ≤ 4*n K*r*decay s x by positivity)
  unfold constant
  linarith

end Window
end Balance
end Density.Norms
