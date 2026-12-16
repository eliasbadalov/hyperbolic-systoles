import Density.CosetSum

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

theorem tilt_of_major (h : MajorInput) : TiltBound := by
  intro K kf kn kt J
  obtain ⟨p,hp⟩ := h K
  have hn : Nat.card (𝓞 K ⧸ J.val) ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (id_ne J)
  have := Nat.finite_of_card_ne_zero hn
  let _ := Fintype.ofFinite (𝓞 K ⧸ J.val)
  choose C hc hC using residue_sum hp J
  refine ⟨∑ b, C b,sum_nonneg (fun b _ => hc b),?_⟩
  intro s hs hs'
  have hh := ((p.total hs).tsum_fiberwise (Ideal.Quotient.mk J.val)).tsum_eq
  rw [tsum_fintype] at hh
  have he := sum_le_sum (s := univ) (fun b _ => hC b s hs hs')
  have hcard : Fintype.card (𝓞 K ⧸ J.val) = J.val.absNorm := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  have ht := (abs_sum_le_sum_abs _ _).trans he
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hcard,hh] at ht
  exact ht

theorem index_of_major (h : MajorInput) : IndexBound :=
  index_of_class_bound (class_of_partial (partial_of_tilt (tilt_of_major h)))

end Density.Norms
