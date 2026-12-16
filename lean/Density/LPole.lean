import Density.LWeight

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

def z (K : Type) [Field K] [NumberField K] (s : ℝ) := ∑' I : Id K, wt s I

theorem z_eq (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    dedekindZeta K s = (z K s : ℂ) := by
  have hs' := lt_trans zero_lt_one hs
  have hsup : Function.support (fun I : Ideal (𝓞 K) => w s I.absNorm) ⊆
      ((Ideal (𝓞 K))⁰ : Set (Ideal (𝓞 K))) := by
    intro I hi
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro he
    apply hi
    change w s I.absNorm = 0
    rw [Ideal.absNorm_eq_zero_iff.mpr he]
    change ((0 : ℕ) : ℝ)^(-s) = 0
    rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hs'.ne')]
  have ha : HasSum (fun I : Ideal (𝓞 K) => w s I.absNorm) (z K s) :=
    (hasSum_subtype_iff_of_support_subset hsup).mp (summable_wt hs).hasSum
  have hh := (ha.tsum_fiberwise (Ideal.absNorm (S := 𝓞 K))).tsum_eq
  rw [← hh,Complex.ofReal_tsum,dedekindZeta,LSeries]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero' (Complex.ofReal_ne_zero.mpr hs'.ne')]
  let F := {I : Ideal (𝓞 K) // I.absNorm = n}
  change _ = (↑(∑' I : F, w s I.val.absNorm) : ℂ)
  have h : (fun I : F => w s I.val.absNorm) = fun _ : F => w s n :=
    funext fun I => congrArg (w s) I.prop
  rw [h,tsum_const,nsmul_eq_mul]
  change _ = (↑((Nat.card F : ℝ) * (n : ℝ)^(-s)) : ℂ)
  rw [Real.rpow_neg (by positivity),Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_cpow (by positivity)]
  simp [F,div_eq_mul_inv]

theorem z_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ => (s-1)*z K s) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  simp [z_eq K hs,Complex.mul_re]

end Density.Norms
