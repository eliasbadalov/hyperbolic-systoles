import Density.PartialZ

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

theorem norm_one (I : Id K) : 1 ≤ (I.val.absNorm : ℝ) :=
  Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (id_ne I)))

theorem wt_anti {s t : ℝ} (h : t ≤ s) (I : Id K) : wt s I ≤ wt t I :=
  Real.rpow_le_rpow_of_exponent_le (norm_one I) (neg_le_neg h)

theorem part_le (c : Cl K) {s : ℝ} (hs : 1 < s) : partZ c s ≤ z K s :=
  Summable.tsum_subtype_le (wt s) {I : Id K | ClassGroup.mk0 I = c}
    (fun _ => (wt_pos _ _).le) (summable_wt hs)

theorem part_nonneg (c : Cl K) (s : ℝ) : 0 ≤ partZ c s :=
  tsum_nonneg fun _ => (wt_pos _ _).le

theorem z_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 → (s-1)*z K s ≤ C := by
  have ht := (z_limit K).eventually (gt_mem_nhds (show dedekindZeta_residue K <
    dedekindZeta_residue K + 1 by linarith))
  obtain ⟨t,ht,hn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  change 1 < t at ht
  refine ⟨max (dedekindZeta_residue K + 1) (z K t),lt_of_lt_of_le
    (by linarith [dedekindZeta_residue_pos K]) (le_max_left _ _),?_⟩
  intro s hs hs'
  rcases lt_or_ge s t with h|h
  · exact le_max_of_le_left (le_of_lt (hn (show s ∈ Set.Ioo 1 t from ⟨hs,h⟩)))
  apply le_max_of_le_right
  have hz : 0 ≤ z K s := tsum_nonneg fun _ => (wt_pos _ _).le
  exact (mul_le_of_le_one_left hz (by linarith)).trans
    ((summable_wt hs).tsum_le_tsum (wt_anti h) (summable_wt ht))

theorem tilt_loss (I : Id K) {s : ℝ} (hs : 1 < s) :
    0 ≤ 1 - (I.val.absNorm : ℝ) * wt s I ∧
      1 - (I.val.absNorm : ℝ) * wt s I ≤ Real.log I.val.absNorm * (s-1) := by
  have hn := norm_one I
  let n := (I.val.absNorm : ℝ)
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have he : n * wt s I = Real.exp (-(Real.log n * (s-1))) := by
    change n * n^(-s) = _
    rw [Real.rpow_def_of_pos hn',show -(Real.log n * (s-1)) = Real.log n + Real.log n * (-s)
      by ring,Real.exp_add,Real.exp_log hn']
  change 0 ≤ 1 - n * wt s I ∧ 1 - n * wt s I ≤ Real.log n * (s-1)
  rw [he]
  have hh : 0 ≤ Real.log n * (s-1) := mul_nonneg (Real.log_nonneg hn) (by linarith)
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
    by linarith [Real.add_one_le_exp (-(Real.log n * (s-1)))]⟩

def TiltBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    ∀ J : Id K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℝ, 1 < s → s ≤ 2 →
        |(J.val.absNorm : ℝ) * (wt s J * partZ (ClassGroup.mk0 J)⁻¹ s) -
          partZ (1 : Cl K) s| ≤ C

theorem partial_of_tilt (h : TiltBound) : PartialBound := by
  intro K kf kn kt c
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective c⁻¹
  obtain ⟨A,hA,ha⟩ := h K J
  obtain ⟨B,hB,hb⟩ := z_uniform K
  have hl := Real.log_nonneg (norm_one J)
  refine ⟨Real.log J.val.absNorm * B + A + 1, by positivity,?_⟩
  intro s hs hs'
  have hi := ha s hs hs'
  rw [hJ,inv_inv] at hi
  obtain ⟨hn,ht⟩ := tilt_loss J hs
  have hp := part_nonneg c s
  have he := mul_le_mul ht (part_le c hs) hp (hn.trans ht)
  have he' := mul_le_mul_of_nonneg_left (hb s hs hs') hl
  rw [abs_le] at hi ⊢
  constructor <;> nlinarith [mul_nonneg hn hp]

end Density.Norms
