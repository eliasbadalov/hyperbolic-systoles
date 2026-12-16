import Density.LocalEuler
import Density.NormPair

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
variable {M : Type} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]

theorem global_compare (hd : finrank K M = 2) (hu : differentIdeal (𝓞 K) (𝓞 M) = ⊤)
    {χ ψ : SignChar (Cl K)} (hχ : ∀ y, χ (normCl K M y) = 1)
    (hψ : ∀ y, ψ (normCl K M y) = 1) {s : ℝ} (hs : 1 < s) :
    (z M s)^2 ≤ z K s * series χ s * series ψ s * series (χ*ψ) s := by
  have ha := (over_prod (K := K) (M := M) hs).pow 2
  have hb := (((euler_prod (summable_wt (K := K) hs)).mul (prod_term χ hs)).mul
    (prod_term ψ hs)).mul (prod_term (χ*ψ) hs)
  apply le_of_tendsto_of_tendsto ha hb
  exact Eventually.of_forall (fun T => Finset.prod_le_prod₀
    (fun P _ => sq_nonneg _) (fun P _ => local_compare hd hu hχ hψ hs P))

theorem pole_comparison (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M]
    (C : ℝ) (h : ∀ s : ℝ, 1 < s → s ≤ 2 → z M s ^ 2 ≤ z K s * C) : False := by
  have ha := (z_limit M).pow 2
  have ht : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.sub_const 1
  have hb := ((z_limit K).mul_const C).mul ht
  have hl : dedekindZeta_residue M ^ 2 ≤ dedekindZeta_residue K * C * 0 := by
    apply le_of_tendsto_of_tendsto ha hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (1:ℝ) < 2 by norm_num))]
      with s (hs : 1 < s) (hs' : s < 2)
    change ((s-1)*z M s)^2 ≤ (s-1)*z K s*C*(s-1)
    rw [mul_pow]
    convert mul_le_mul_of_nonneg_left (h s hs hs'.le) (sq_nonneg (s-1)) using 1
    ring
  rw [mul_zero] at hl
  exact (pow_pos (dedekindZeta_residue_pos M) 2).not_ge hl

theorem index_of_class_bound (hb : ClassBound) : IndexBound := by
  intro K M kf mf kn mn ma kt mt mg hd hu
  by_contra! h
  obtain ⟨χ,ψ,ha,hb',hc,hχ,hψ⟩ := norm_pair hd h
  obtain ⟨A,hA,h₁⟩ := hb K χ ha
  obtain ⟨B,hB,h₂⟩ := hb K ψ hb'
  obtain ⟨C,hC,h₃⟩ := hb K (χ*ψ) hc
  apply pole_comparison K M (A*B*C)
  intro s hs hs'
  have hz : 0 ≤ z K s := tsum_nonneg fun I => (wt_pos s I).le
  refine (global_compare hd hu hχ hψ hs).trans ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hz,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h₁ s hs hs') hz) (abs_nonneg _)) (abs_nonneg _) |>.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h₂ s hs hs') (by positivity)) (h₃ s hs hs')
      (abs_nonneg _) (by positivity))

end Density.Norms
