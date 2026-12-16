import Density.CompareEuler

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

abbrev InClass (c : Cl K) := {I : Id K // ClassGroup.mk0 I = c}

def partZ (c : Cl K) (s : ℝ) := ∑' I : InClass c, wt s I.val

theorem series_decomp (χ : SignChar (Cl K)) {s : ℝ} (hs : 1 < s) :
    series χ s = ∑ c : Cl K, (χ c : ℝ) * partZ c s := by
  have h := ((summable_term χ hs).hasSum.tsum_fiberwise ClassGroup.mk0).tsum_eq
  rw [series,← h,tsum_fintype]
  refine sum_congr rfl fun c _ => ?_
  unfold partZ
  rw [← tsum_mul_left]
  exact tsum_congr fun I : InClass c => by
    change (χ (ClassGroup.mk0 I.val) : ℝ) * wt s I.val = _
    rw [I.prop]

theorem sign_vanish (χ : SignChar (Cl K)) (hχ : χ ≠ 1) : ∑ c : Cl K, (χ c : ℝ) = 0 := by
  obtain ⟨x,hx⟩ : ∃ x, χ x ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext h)
  have he : (χ x : ℝ) * ∑ c : Cl K, (χ c : ℝ) = ∑ c : Cl K, (χ c : ℝ) := by
    rw [mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft x) (fun c => (χ c : ℝ)))
    refine sum_congr rfl fun c _ => ?_
    change _ = (χ (x*c) : ℝ)
    rw [map_mul,Units.val_mul]
  have hn : (χ x : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr fun h => hx (Units.ext h)
  exact (mul_eq_zero.mp (show ((χ x : ℝ)-1) * ∑ c : Cl K, (χ c : ℝ) = 0 by
    rw [sub_one_mul,he,sub_self])).resolve_left hn

def PartialBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    ∀ c : Cl K, ∃ C : ℝ, 0 < C ∧
      ∀ s : ℝ, 1 < s → s ≤ 2 → |partZ c s - partZ (1 : Cl K) s| ≤ C

theorem class_of_partial (hp : PartialBound) : ClassBound := by
  intro K kf kn kt χ hχ
  choose C hC h using hp K
  refine ⟨∑ c, C c,sum_pos (fun i _ => hC i) univ_nonempty,?_⟩
  intro s hs hs'
  have he : series χ s = ∑ c : Cl K, (χ c : ℝ) * (partZ c s - partZ (1 : Cl K) s) := by
    simp only [series_decomp χ hs,mul_sub,sum_sub_distrib,← sum_mul,sign_vanish χ hχ,
      zero_mul,sub_zero]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro c _
  rw [abs_mul]
  rcases signs χ c with h'|h' <;> simpa [h'] using h c s hs hs'

end Density.Norms
