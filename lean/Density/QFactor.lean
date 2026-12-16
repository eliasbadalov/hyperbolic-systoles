import Density.QConductor

open Finset
open scoped Classical
noncomputable section
namespace Density.Fourier

variable {R : Type} [CommRing R] {A I : Ideal R}

theorem factors (ψ : AddChar (R ⧸ A) ℂ) (h : conductor ψ = I) :
    ∃ χ : AddChar (R ⧸ I) ℂ, ∀ x : R, χ (Ideal.Quotient.mk I x) = ψ (Ideal.Quotient.mk A x) := by
  choose g hg using (Ideal.Quotient.mk_surjective (I := I))
  let f (x : R ⧸ I) := ψ (Ideal.Quotient.mk A (g x))
  have hf (x : R) : f (Ideal.Quotient.mk I x) = ψ (Ideal.Quotient.mk A x) := by
    have hr := (show I ≤ conductor ψ from h.ge) (Ideal.Quotient.eq.mp (hg (Ideal.Quotient.mk I x)))
    change ψ.mulShift (Ideal.Quotient.mk A (g (Ideal.Quotient.mk I x) - x)) = 0 at hr
    have he := AddChar.eq_zero_iff.mp hr 1
    rw [AddChar.mulShift_apply,mul_one,map_sub] at he
    conv_lhs => unfold f
    rw [← sub_add_cancel (Ideal.Quotient.mk A (g (Ideal.Quotient.mk I x))) (Ideal.Quotient.mk A x),
      AddChar.map_add_eq_mul,he,one_mul]
  refine ⟨⟨f,?_,?_⟩,hf⟩
  · simpa using hf 0
  · intro x y
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add,hf,hf,hf,map_add,AddChar.map_add_eq_mul]

theorem conductor_card [Finite (R ⧸ I)] (A : Ideal R) :
    Nat.card {ψ : AddChar (R ⧸ A) ℂ // conductor ψ = I} ≤ Nat.card (R ⧸ I) := by
  let T := {ψ : AddChar (R ⧸ A) ℂ // conductor ψ = I}
  choose χ hχ using fun ψ : T => factors ψ.val ψ.property
  have hi : Function.Injective χ := by
    intro ψ φ he
    apply Subtype.ext
    ext x
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hχ ψ u,he,hχ φ u]
  let := Fintype.ofFinite (R ⧸ I)
  refine (Nat.card_le_card_of_injective χ hi).trans_eq ?_
  rw [Nat.card_eq_fintype_card,AddChar.card_eq,Nat.card_eq_fintype_card]

end Density.Fourier
