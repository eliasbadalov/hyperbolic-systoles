import Density.QZeros

open Finset
open scoped Classical
noncomputable section
namespace Density.Fourier

variable {R : Type} [CommRing R] {A I : Ideal R}

def conductor (ψ : AddChar (R ⧸ A) ℂ) : Ideal R :=
  Ideal.comap (Ideal.Quotient.mk A) (radical ψ)

theorem le_conductor (ψ : AddChar (R ⧸ A) ℂ) : A ≤ conductor ψ := by
  intro x hx
  change Ideal.Quotient.mk A x ∈ radical ψ
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  exact Ideal.zero_mem _

theorem mem_conductor (ψ : AddChar (R ⧸ A) ℂ) (x : R ⧸ A) :
    x ∈ radical ψ ↔ Ideal.Quotient.factor (le_conductor ψ) x = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem kernel_size (h : A ≤ I) (c : R) :
    Nat.card {x : R ⧸ A // Ideal.Quotient.mk I c * Ideal.Quotient.factor h x = 0} *
      Nat.card (R ⧸ I) =
    Nat.card (R ⧸ A) * Nat.card (R ⧸ (I ⊔ Ideal.span {c})) := by
  let J := I ⊔ Ideal.span {c}
  have hi : I ≤ J := le_sup_left
  let f := (AddMonoidHom.mulLeft (Ideal.Quotient.mk I c)).comp
    (Ideal.Quotient.factor h).toAddMonoidHom
  let g := (Ideal.Quotient.factor hi).toAddMonoidHom
  have he : f.range = g.ker := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      change Ideal.Quotient.factor hi (Ideal.Quotient.mk I c * Ideal.Quotient.factor h x) = 0
      rw [map_mul,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem.mpr
        (show c ∈ J from (le_sup_right : Ideal.span {c} ≤ J)
          (Ideal.subset_span (Set.mem_singleton _))),zero_mul]
    · obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
      intro hu
      change Ideal.Quotient.factor hi (Ideal.Quotient.mk I u) = 0 at hu
      rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem] at hu
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hw
      refine ⟨Ideal.Quotient.mk A t,?_⟩
      change Ideal.Quotient.mk I c * Ideal.Quotient.factor h (Ideal.Quotient.mk A t) = _
      rw [Ideal.Quotient.factor_mk,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hv,zero_add,map_mul]
  have hg := AddSubgroup.card_ker_mul_card_of_surjective
    (f := g) (Ideal.Quotient.factor_surjective hi)
  change Nat.card f.ker * Nat.card (R ⧸ I) = Nat.card (R ⧸ A) * Nat.card (R ⧸ J)
  rw [← hg,← he,← mul_assoc,AddSubgroup.card_ker_mul_card_range]

theorem count_formula (ψ : AddChar (R ⧸ A) ℂ) (c : R) :
    count ψ (Ideal.Quotient.mk A c) * Nat.card (R ⧸ conductor ψ) =
    Nat.card (R ⧸ A) * Nat.card (R ⧸ (conductor ψ ⊔ Ideal.span {2*c})) := by
  refine Eq.trans ?_ (kernel_size (le_conductor ψ) (2*c))
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro d
  simp only [mem_conductor,map_mul,map_ofNat,Ideal.Quotient.factor_mk]

end Density.Fourier
