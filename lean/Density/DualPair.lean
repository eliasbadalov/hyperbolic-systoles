import Density.NormIndex
import Mathlib.Algebra.Module.ZMod

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open GS Tower

abbrev SignChar (G : Type) [CommGroup G] := G →* ℝˣ

theorem signs {G : Type} [CommGroup G] [Finite G] (χ : SignChar G) (x : G) :
    (χ x : ℝ) = 1 ∨ (χ x : ℝ) = -1 := by
  have h : (χ x : ℝ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val,← map_pow,pow_card_eq_one',map_one,Units.val_one]
  have hh := congrArg abs h
  rw [abs_pow,abs_one] at hh
  have ha : |(χ x : ℝ)| = 1 := (pow_left_inj₀ (abs_nonneg _) zero_le_one Nat.card_pos.ne').mp
    (hh.trans (one_pow _).symm)
  exact abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp ha

theorem dual_pair (G : Type) [CommGroup G] [Finite G]
    (he : ∀ x : G, x^2 = 1) (h : 2 < Nat.card G) :
    ∃ χ ψ : SignChar G, χ ≠ 1 ∧ ψ ≠ 1 ∧ χ ≠ ψ := by
  let _ : Module F₂ (Additive G) := AddCommGroup.zmodModule (n := 2) (fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul,he]; rfl)
  let D := Dual F₂ (Additive G)
  have : Finite D := Finite.of_injective (fun f : D => ⇑f) DFunLike.coe_injective
  have hc : Nat.card D = Nat.card G := by
    rw [show Nat.card G = Nat.card (Additive G) from rfl]
    unfold D
    rw [Module.natCard_eq_pow_finrank (K := F₂),Module.natCard_eq_pow_finrank (K := F₂)
      (V := Additive G),Subspace.dual_finrank_eq]
  let l : D → SignChar G := fun f => {
    toFun x := eps ℝ (f (Additive.ofMul x))
    map_one' := by change eps ℝ (f 0) = 1; rw [map_zero,eps_zero]
    map_mul' x y := by rw [ofMul_mul,map_add,eps_add] }
  have hi : Function.Injective l := by
    intro f g heq
    ext x
    exact eps_inj (DFunLike.congr_fun heq x.toMul)
  let _ := Fintype.ofFinite D
  rw [← hc,Nat.card_eq_fintype_card] at h
  obtain ⟨a,b,c,hab,hac,hbc⟩ := Fintype.two_lt_card_iff.mp h
  exact ⟨l a / l c,l b / l c,fun h => hac (hi (div_eq_one.mp h)),
    fun h => hbc (hi (div_eq_one.mp h)),fun h => hab (hi (div_left_inj.mp h))⟩

end Density.Norms
