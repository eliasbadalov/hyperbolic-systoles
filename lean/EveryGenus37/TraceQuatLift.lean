import Density.QUnits
import Mathlib.GroupTheory.Index

/-! Count lifts in the explicit quaternion order. If the reduction ideal
is square-zero and 2 is invertible, every norm-one element lifts. Its
kernel is parametrized by three independent infinitesimal coordinates. -/

namespace EveryGenus37.Trace

open Density.Quat

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : R)

def reduceOnes : Ones a b →* Ones (f a) (f b) where
  toFun x := ⟨coeff f a b x, mem_ones (coeff_norm f x)⟩
  map_one' := Subtype.ext (map_one (coeff f a b))
  map_mul' x y := Subtype.ext (map_mul (coeff f a b) x y)

private theorem normalize_square {d u : R} (hd : d ^ 2 = 0) (hu : 2 * u = 1) :
    (1 - u * d) ^ 2 * (d + 1) = 1 := by
  linear_combination (u ^ 2 * (d + 1) - 2 * u) * hd - d * hu

theorem reduceOnes_surjective (h₂ : IsUnit (2 : R))
    (hf : Function.Surjective f) (hk : ∀ t, f t = 0 → t ^ 2 = 0) :
    Function.Surjective (reduceOnes f a b) := by
  intro y
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h₂
  obtain ⟨r, hr⟩ := hf y.val.re
  obtain ⟨i, hi⟩ := hf y.val.imI
  obtain ⟨j, hj⟩ := hf y.val.imJ
  obtain ⟨k, hk'⟩ := hf y.val.imK
  let x : Q a b := ⟨r, i, j, k⟩
  have hx : changeRing f a b x = y.val := QuaternionAlgebra.ext hr hi hj hk'
  let d := nrd x - 1
  have hd : f d = 0 := by
    unfold d
    rw [map_sub, ← nrd_change, hx, norm_one, map_one, sub_self]
  let A := algebraMap R (Q a b) (1 - u * d)
  have hnorm : nrd (A * x) = 1 := by
    have hA : nrd A = (1 - u * d) ^ 2 := by
      rw [nrd_eq]
      change (1 - u * d) ^ 2 - a * 0 ^ 2 - b * 0 ^ 2 + a * b * 0 ^ 2 = _
      ring
    rw [nrd_mul, hA, show nrd x = d + 1 from (sub_add_cancel _ _).symm]
    exact normalize_square (hk d hd) hu
  refine ⟨⟨A * x, mem_ones hnorm⟩, Subtype.ext ?_⟩
  change changeRing f a b (A * x) = _
  have hA : changeRing f a b A = 1 := by
    apply QuaternionAlgebra.ext
    · change f (1 - u * d) = 1
      rw [map_sub, map_mul, hd, mul_zero, sub_zero, map_one]
    all_goals exact map_zero f
  rw [map_mul, hA, one_mul, hx]

private theorem kernel_re (h₂ : IsUnit (2 : R))
    (hk : ∀ t, f t = 0 → t ^ 2 = 0) (x : (reduceOnes f a b).ker) :
    x.val.val.re = 1 := by
  have h : changeRing f a b x.val.val = 1 :=
    congrArg Subtype.val (show reduceOnes f a b x.val = 1 from x.property)
  have hr : f (x.val.val.re - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg QuaternionAlgebra.re h
  have hi := hk _ (show f x.val.val.imI = 0 from congrArg QuaternionAlgebra.imI h)
  have hj := hk _ (show f x.val.val.imJ = 0 from congrArg QuaternionAlgebra.imJ h)
  have hl := hk _ (show f x.val.val.imK = 0 from congrArg QuaternionAlgebra.imK h)
  have hn := norm_one x.val
  rw [nrd_eq, hi, hj, hl, mul_zero, mul_zero, mul_zero, sub_zero, sub_zero, add_zero] at hn
  apply h₂.mul_left_cancel
  linear_combination hn - hk _ hr

def kernel_equiv (h₂ : IsUnit (2 : R)) (hk : ∀ t, f t = 0 → t ^ 2 = 0) :
    (reduceOnes f a b).ker ≃
      f.toAddMonoidHom.ker × f.toAddMonoidHom.ker × f.toAddMonoidHom.ker := by
  let K := f.toAddMonoidHom.ker
  let coords (x : (reduceOnes f a b).ker) : K × K × K := by
    have h : changeRing f a b x.val.val = 1 :=
      congrArg Subtype.val (show reduceOnes f a b x.val = 1 from x.property)
    exact ⟨⟨x.val.val.imI, congrArg QuaternionAlgebra.imI h⟩,
      ⟨x.val.val.imJ, congrArg QuaternionAlgebra.imJ h⟩,
      ⟨x.val.val.imK, congrArg QuaternionAlgebra.imK h⟩⟩
  let back (y : K × K × K) : (reduceOnes f a b).ker := by
    let q : Q a b := ⟨1, y.1.val, y.2.1.val, y.2.2.val⟩
    have h : nrd q = 1 := by
      rw [nrd_eq]
      change 1 ^ 2 - a * y.1.val ^ 2 - b * y.2.1.val ^ 2 + a * b * y.2.2.val ^ 2 = _
      rw [hk _ y.1.property, hk _ y.2.1.property, hk _ y.2.2.property]
      ring
    refine ⟨⟨q, mem_ones h⟩, ?_⟩
    apply Subtype.ext
    change changeRing f a b q = 1
    exact QuaternionAlgebra.ext (map_one f) y.1.property y.2.1.property y.2.2.property
  refine ⟨coords, back, ?_, fun _ => rfl⟩
  intro x
  exact Subtype.ext (Subtype.ext (QuaternionAlgebra.ext
    (kernel_re f a b h₂ hk x).symm rfl rfl rfl))

theorem card_lift (h₂ : IsUnit (2 : R)) (hf : Function.Surjective f)
    (hk : ∀ t, f t = 0 → t ^ 2 = 0) :
    Nat.card (Ones a b) =
      Nat.card f.toAddMonoidHom.ker ^ 3 * Nat.card (Ones (f a) (f b)) := by
  rw [← Subgroup.card_ker_mul_card_of_surjective (reduceOnes_surjective f a b h₂ hf hk),
    Nat.card_congr (kernel_equiv f a b h₂ hk), Nat.card_prod, Nat.card_prod]
  ring

end

end EveryGenus37.Trace
