import Density.QUnits
import Density.BinaryNorm
import EveryGenus37.TraceIndexLocal

/-! The nondegenerate residue algebra is explicitly a matrix algebra. -/

namespace EveryGenus37.Trace

open Density.Quat
open scoped MatrixGroups

variable {k : Type} [Field k] {u v b : k}

private theorem mat_shape (h : u ^ 2 - (-1 : k) * v ^ 2 = b) (x : Q (-1) b) :
    mat h x = !![x.re + u*x.imJ - v*x.imK, -x.imI + v*x.imJ + u*x.imK;
      x.imI + v*x.imJ + u*x.imK, x.re - u*x.imJ + v*x.imK] := by
  change (matrixBasis h).lift x = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuaternionAlgebra.Basis.lift, matrixBasis, Algebra.algebraMap_eq_smul_one] <;> ring

theorem mat_inj (h₂ : (2 : k) ≠ 0) (hb : b ≠ 0) (h : u ^ 2 - (-1 : k) * v ^ 2 = b) :
    Function.Injective (mat h) := by
  have hk (x : Q (-1) b) (hx : mat h x = 0) : x = 0 := by
    rw [mat_shape] at hx
    have e₀ := Matrix.ext_iff.mpr hx 0 0
    have e₁ := Matrix.ext_iff.mpr hx 0 1
    have e₂ := Matrix.ext_iff.mpr hx 1 0
    have e₃ := Matrix.ext_iff.mpr hx 1 1
    simp at e₀ e₁ e₂ e₃
    apply QuaternionAlgebra.ext
    · change x.re = 0
      apply mul_left_cancel₀ h₂
      linear_combination e₀ + e₃
    · change x.imI = 0
      apply mul_left_cancel₀ h₂
      linear_combination e₂ - e₁
    · change x.imJ = 0
      apply mul_left_cancel₀ (mul_ne_zero h₂ hb)
      linear_combination u * e₀ + v * e₁ + v * e₂ - u * e₃ - 2 * x.imJ * h
    · change x.imK = 0
      apply mul_left_cancel₀ (mul_ne_zero h₂ hb)
      linear_combination -v * e₀ + u * e₁ + u * e₂ + v * e₃ - 2 * x.imK * h
  intro x y he
  exact sub_eq_zero.mp (hk _ (by rw [map_sub, he, sub_self]))

theorem split_card [Finite k] (h₂ : (2 : k) ≠ 0) (hb : b ≠ 0) :
    Nat.card (Ones (-1 : k) b) = Nat.card k * (Nat.card k ^ 2 - 1) := by
  obtain ⟨u, v, he⟩ := finite_squares h₂ b
  have h : u ^ 2 - (-1 : k) * v ^ 2 = b := by simpa using he
  have hi := mat_inj h₂ hb h
  have hs : Function.Surjective (mat h) := by
    suffices Function.Bijective (mat h) from this.2
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨hi, ?_⟩
    rw [Nat.card_congr (QuaternionAlgebra.equivProd (-1 : k) 0 b)]
    change Nat.card (k × k × k × k) = Nat.card (Fin 2 → Fin 2 → k)
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin]
    ring
  let f (x : Ones (-1 : k) b) : SL(2, k) := ⟨mat h x.val, (mat_det h _).trans (norm_one x)⟩
  have hbi : Function.Bijective f := by
    refine ⟨fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e)), ?_⟩
    intro A
    obtain ⟨x, hx⟩ := hs A.val
    have hn : nrd x = 1 := by rw [← mat_det h, hx, A.det_coe]
    exact ⟨⟨x, mem_ones hn⟩, Subtype.ext hx⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbi),
    card_sl_residue (RingHom.id k) Function.surjective_id
      (fun _ hn => isUnit_iff_ne_zero.mpr hn) 1 (one_mul _).symm, one_pow, mul_comm]

end EveryGenus37.Trace
