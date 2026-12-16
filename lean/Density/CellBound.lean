import Density.ManyVectors

open MeasureTheory Finset Module Matrix
open scoped ENNReal Pointwise
noncomputable section
namespace Density.Lattice

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A box enclosing the cell translates at all the specified lattice points
has volume at least the sum of their cell volumes. -/
theorem box_points (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → C ≤ X →
    ∀ (T : Type) [Fintype T] (f : T → ι → ℝ), Function.Injective f →
      (∀ t, f t ∈ Submodule.span ℤ (Set.range (columnBasis A ha))) →
      (∀ t i, |f t i| ≤ X) → Fintype.card T * |A.det| ≤ (4*X)^Fintype.card ι := by
  let B := columnBasis A ha
  let G := Submodule.span ℤ (Set.range B)
  let F := ZSpan.fundamentalDomain B
  obtain ⟨C,hC⟩ := (ZSpan.fundamentalDomain_isBounded B).exists_norm_le
  refine ⟨C,?_⟩
  intro X hx hcx T _ f hf hg hu
  let S := Set.Icc (fun _ : ι => -2*X) (fun _ => 2*X)
  let g (t : T) : G := ⟨f t,hg t⟩
  have hi : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  have he (t : T) : (g t +ᵥ S) ∩ F = F := by
    apply Set.inter_eq_self_of_subset_right
    intro x h
    have hc (i : ι) : |x i| ≤ X := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans ((hC x h).trans hcx)
    refine ⟨x-f t,?_,show f t + (x-f t) = x from add_sub_cancel _ _⟩
    constructor <;> intro i
    · change -2*X ≤ x i - f t i
      linarith [(abs_le.mp (hc i)).1,(abs_le.mp (hu t i)).2]
    · change x i - f t i ≤ 2*X
      linarith [(abs_le.mp (hc i)).2,(abs_le.mp (hu t i)).1]
  choose c hc using column_span A ha
  have inj : Function.Injective c := fun x y h => Subtype.ext ((hc x).symm.trans (h ▸ hc y))
  let : Countable G := Function.Injective.countable inj
  let : VAddInvariantMeasure G (ι → ℝ) volume :=
    ⟨fun u _ hs => VAddInvariantMeasure.measure_preimage_vadd u.val hs⟩
  have hh := ENNReal.tsum_comp_le_tsum_of_injective hi (fun u : G => volume ((u +ᵥ S) ∩ F))
  change ∑' t, volume ((g t +ᵥ S) ∩ F) ≤ ∑' u : G, volume ((u +ᵥ S) ∩ F) at hh
  rw [← (ZSpan.isAddFundamentalDomain B volume).measure_eq_tsum S,tsum_fintype] at hh
  simp only [he,sum_const,card_univ,nsmul_eq_mul,F,B,vol_columns] at hh
  unfold S at hh
  rw [Real.volume_Icc_pi] at hh
  simp only [show 2*X- -2*X = 4*X by ring,prod_const,card_univ,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ 4*X)] at hh
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

end Density.Lattice
