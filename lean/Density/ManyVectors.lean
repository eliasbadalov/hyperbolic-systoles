import Density.Multiplicity

open MeasureTheory Finset Module Matrix
open scoped ENNReal Pointwise
namespace Density.Lattice

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Quantitative Blichfeldt bound with no choice of fundamental cell for
the quaternion group. The output consists of ordinary integer vectors. -/
theorem many_vectors (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) {M R : ℝ}
    (hm : 0 ≤ M) (hr : 0 < R) (h : M * |A.det| < R ^ Fintype.card ι) :
    ∃ t : Finset (ι → ℤ), M < t.card ∧
      ∀ z ∈ t, ∀ i : ι, |(A *ᵥ fun j => (z j:ℝ)) i| ≤ R := by
  classical
  let B := columnBasis A ha
  let G := Submodule.span ℤ (Set.range B)
  let S := Set.Icc (0 : ι → ℝ) (fun _ => R)
  choose c hc using column_span A ha
  have inj : Function.Injective c := by
    intro x y he
    exact Subtype.ext ((hc x).symm.trans (he ▸ hc y))
  let : Countable G := Function.Injective.countable inj
  let : VAddInvariantMeasure G (ι → ℝ) volume :=
    ⟨fun g _ hs => VAddInvariantMeasure.measure_preimage_vadd g.val hs⟩
  have hl : ENNReal.ofReal M * volume (ZSpan.fundamentalDomain B) < volume S := by
    unfold S B
    rw [vol_columns, ← ENNReal.ofReal_mul hm,Real.volume_Icc_pi]
    simp only [Pi.zero_apply,sub_zero,prod_const,card_univ,← ENNReal.ofReal_pow hr.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h
  have he : ∃ (x : ι → ℝ) (t : Finset G), (∀ g ∈ t, x ∈ g +ᵥ S) ∧ M < t.card := by
    by_contra! hn
    refine hl.not_ge (multiplicity (ZSpan.isAddFundamentalDomain B volume)
      measurableSet_Icc _ (fun x t ht => ?_))
    simpa using ENNReal.ofReal_le_ofReal (hn x t ht)
  obtain ⟨x,t,ht,hs⟩ := he
  obtain ⟨p,hp⟩ := card_pos.mp (by exact_mod_cast hm.trans_lt hs)
  let f : G → (ι → ℤ) := fun q => c (q-p)
  have hf : Function.Injective f := fun _ _ h => sub_left_inj.mp (inj h)
  refine ⟨t.image f,by rwa [card_image_of_injective _ hf],?_⟩
  intro z hz i
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,hv'⟩ := ht p hp
  obtain ⟨w,hw,hw'⟩ := ht q hq
  have heq : p.val + v = q.val + w := hv'.trans hw'.symm
  have heq' := congrFun heq i
  change p.val i + v i = q.val i + w i at heq'
  unfold f
  rw [hc]
  change |q.val i - p.val i| ≤ R
  rw [abs_le]
  have hv0 : 0 ≤ v i := hv.1 i
  have hv1 : v i ≤ R := hv.2 i
  have hw0 : 0 ≤ w i := hw.1 i
  have hw1 : w i ≤ R := hw.2 i
  constructor <;> linarith

end Density.Lattice
