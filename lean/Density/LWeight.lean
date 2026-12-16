import Density.NormClasses
import Density.Zeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

def w (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

theorem w_nonneg (s : ℝ) (n : ℕ) : 0 ≤ w s n := Real.rpow_nonneg (by positivity) _

def wt (s : ℝ) : Id K →* ℝ where
  toFun I := w s I.val.absNorm
  map_one' := by change w s (Ideal.absNorm (1 : Ideal (𝓞 K))) = 1; rw [map_one,map_one]
  map_mul' I J := by
    change w s (Ideal.absNorm (I.val * J.val)) = w s I.val.absNorm * w s J.val.absNorm
    rw [map_mul,map_mul]

theorem wt_pos (s : ℝ) (I : Id K) : 0 < wt s I := by
  have h : I.val.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (id_ne I)
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) _

theorem coord_inj (K : Type) [Field K] [NumberField K] :
    Function.Injective (fun I : Id K => Zeta.coords (normalizedFactors I.val)) := by
  intro I J he
  have h := congrArg Multiset.prod (Zeta.coords_inj (Zeta.max_factors I.val)
    (Zeta.max_factors J.val) he)
  rw [Ideal.prod_normalizedFactors_eq_self (id_ne I),Ideal.prod_normalizedFactors_eq_self (id_ne J)] at h
  exact Subtype.ext h

theorem summable_wt {s : ℝ} (hs : 1 < s) : Summable (wt (K := K) s) := by
  have hn : Summable (w s) := Real.summable_nat_rpow.mpr (neg_lt_neg hs)
  let d := finrank ℚ K
  let code := fun I : Id K => Zeta.coords (normalizedFactors I.val)
  apply summable_of_sum_le (fun I => (wt_pos s I).le) (c := (∑' n, w s n)^d)
  intro t
  let B := t.sup fun I => univ.sup (code I)
  have ht : t.image code ⊆ Fintype.piFinset (fun _ : Fin d => range (B+1)) := by
    intro v hv
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le
      ((le_sup (f := code I) (mem_univ i)).trans (le_sup (f := fun J => univ.sup (code J)) hI)))
  calc
    _ = ∑ v ∈ t.image code, ∏ i, w s (v i) := by
      rw [sum_image (coord_inj K).injOn]
      refine sum_congr rfl fun I _ => ?_
      rw [← map_prod]
      rw [Zeta.coords_prod,Ideal.prod_normalizedFactors_eq_self (id_ne I)]
      rfl
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin d => range (B+1)), ∏ i, w s (v i) :=
      sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => prod_nonneg fun _ _ => w_nonneg _ _
    _ = (∑ i ∈ range (B+1), w s i)^d := (sum_pow' _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => w_nonneg _ _)
      (hn.sum_le_tsum _ fun _ _ => w_nonneg _ _) d

end Density.Norms
