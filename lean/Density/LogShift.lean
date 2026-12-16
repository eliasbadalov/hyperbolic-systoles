import Density.LogDirection

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
namespace Balance

theorem log_close {a b r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hs : r < 1/2)
    (h : |a-b| ≤ a*r) : 0 < b ∧ |Real.log a - Real.log b| ≤ 2*r := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h' : a ≤ 2*b := by nlinarith
  have hb : 0 < b := by linarith
  have h1 : Real.log a - Real.log b ≤ a/b - 1 := by
    rw [← Real.log_div ha.ne' hb.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log b - Real.log a ≤ b/a - 1 := by
    rw [← Real.log_div hb.ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have ha' : a/b ≤ 1+2*r := (div_le_iff₀ hb).mpr (by nlinarith)
  have hb' : b/a ≤ 1+r := (div_le_iff₀ ha).mpr (by nlinarith)
  exact ⟨hb,abs_le.mpr ⟨by linarith,by linarith⟩⟩

omit [NumberField K] in
theorem place_change (v : InfinitePlace K) (x t : 𝓞 K) :
    |v (x:K) - v (↑(x+t : 𝓞 K) : K)| ≤ v (t:K) := by
  rw [← norm_embedding_eq,← norm_embedding_eq,← norm_embedding_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev,← map_sub,show (↑(x+t : 𝓞 K):K) = (x:K)+(t:K) from rfl,
    add_sub_cancel_left]

def scale (t : 𝓞 K) (R : ℝ) :=
  ‖fun v : InfinitePlace K => v (t:K)‖ * Real.exp (n K * R)

theorem scale_pos (t : 𝓞 K) (R : ℝ) : 0 ≤ scale t R :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

variable [IsTotallyReal K]

theorem change_rel {x : 𝓞 K} (hx : x ≠ 0) {R : ℝ} (h : ‖D x‖ ≤ R)
    (t : 𝓞 K) (v : InfinitePlace K) :
    |v (x:K) - v (↑(x+t : 𝓞 K) : K)| ≤ v (x:K) * (scale t R * Real.exp (-mean x)) := by
  have hn : v (t:K) ≤ ‖fun v : InfinitePlace K => v (t:K)‖ :=
    (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (fun w : InfinitePlace K => w (t:K)) v))
  have ht : 1 ≤ v (x:K) * Real.exp (n K * R) * Real.exp (-mean x) := by
    nth_rw 1 [← Real.exp_log (vpos hx v)]
    rw [← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
    linarith [(abs_le.mp (dir_bound hx h v)).1]
  apply ((place_change v x t).trans hn).trans
  unfold scale
  convert le_mul_of_one_le_right (norm_nonneg (fun v : InfinitePlace K => v (t:K))) ht using 1
  ring

theorem log_control {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v : InfinitePlace K, |Real.log (v (x:K)) - Real.log (v (y:K))| ≤ 2*r) :
    |Real.log (size x) - Real.log (size y)| ≤ n K * (2*r) ∧ ‖D x - D y‖ ≤ 4*r := by
  have ht : |Real.log (size x) - Real.log (size y)| ≤ n K * (2*r) := by
    rw [log_prod hx,log_prod hy,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (fun v _ => h v)).trans ?_)
    rw [card_univ,nsmul_eq_mul]
    exact le_rfl
  refine ⟨ht,?_⟩
  have hm : |mean x - mean y| ≤ 2*r := by
    rw [mean,mean,← sub_div,abs_div,abs_of_pos (n_pos K),div_le_iff₀ (n_pos K),mul_comm]
    exact ht
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4*r)).mpr
  intro v
  rw [Real.norm_eq_abs,Pi.sub_apply,D,D,abs_le]
  constructor <;> linarith [(abs_le.mp hm).1,(abs_le.mp hm).2,
    (abs_le.mp (h v.val)).1,(abs_le.mp (h v.val)).2]

end Balance
end Density.Norms
