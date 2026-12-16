import Mathlib.RingTheory.Trace.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Trace reduction in a split prime-power fibre. A basis is only needed
over the localized DVR. No global freeness or Galois assumption is used. -/

namespace EveryGenus37.Trace

open Module

variable {R S A ι : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R S]
    [Fintype ι]

/-- When all residue coordinates are attainable, trace reduction is the sum
of the coordinates. The residue algebra may have nilpotents. -/
theorem reduced_trace (b : Basis ι R S) (φ : R →+* A) (σ : ι → S →+* A)
    (hσ : ∀ i x, σ i (algebraMap R S x) = φ x)
    (hfull : Function.Surjective (fun x : S => fun i => σ i x)) (x : S) :
    φ (Algebra.trace R S x) = ∑ i, σ i x := by
  classical
  let V : Matrix ι ι A := Matrix.of (fun i j => σ i (b j))
  have hV (i : ι) (y : S) : ∑ j, V i j * φ (b.repr y j) = σ i y := by
    conv_rhs => rw [← b.sum_repr y, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, map_mul, hσ, mul_comm]
    rfl
  choose r hr using (fun j => hfull (fun i => (1 : Matrix ι ι A) i j))
  let W : Matrix ι ι A := Matrix.of (fun i j => φ (b.repr (r j) i))
  have hVW : V * W = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    exact (hV i (r j)).trans (congrFun (hr j) i)
  have hWV : W * V = 1 := mul_eq_one_comm.mp hVW
  let U := (Algebra.leftMulMatrix b x).map φ
  have hVU : V * U = Matrix.diagonal (fun i => σ i x) * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [U, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    rw [hV, map_mul]
    rfl
  rw [Algebra.trace_eq_matrix_trace b, AddMonoidHom.map_trace]
  change U.trace = _
  calc
    U.trace = (V * U * W).trace := by rw [Matrix.trace_mul_cycle, hWV, one_mul]
    _ = _ := by rw [hVU, Matrix.mul_assoc, hVW, mul_one, Matrix.trace_diagonal]

section Dedekind

open nonZeroDivisors

variable [IsDedekindDomain R] [IsDomain S] [IsIntegrallyClosed S]
    [Module.IsTorsionFree R S] [Module.Finite R S]

/-- General prime powers, with no assumption that the upper ring admits a
global integral basis. Full splitting is specified by the surjective tuple
of compatible reduction maps, one per slot. -/
theorem intTrace_mod (P : Ideal R) [P.IsMaximal] (m : ℕ)
    (σ : ι → S →+* R ⧸ (P ^ m))
    (hσ : ∀ i x, σ i (algebraMap R S x) = Ideal.Quotient.mk (P ^ m) x)
    (hfull : Function.Surjective (fun x : S => fun i => σ i x))
    (hcard : Fintype.card ι = Module.finrank R S) (x : S) :
    Ideal.Quotient.mk (P ^ m) (Algebra.intTrace R S x) = ∑ i, σ i x := by
  classical
  let Rₚ := Localization.AtPrime P
  let Sₚ := Localization (Algebra.algebraMapSubmonoid S P.primeCompl)
  have hP := P.primeCompl_le_nonZeroDivisors
  have hs : Algebra.algebraMapSubmonoid S P.primeCompl ≤ S⁰ :=
    Submonoid.map_le_of_le_comap _ <| hP.trans
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective _ _))
  have : IsIntegrallyClosed Sₚ := isIntegrallyClosed_of_isLocalization _ _ hs
  have hdim : Module.finrank Rₚ Sₚ = Fintype.card ι := by
    rw [IsLocalization.finrank_eq Rₚ P.primeCompl hP, hcard]
    exact IsLocalizedModule.finrank_eq P.primeCompl
      (IsScalarTower.toAlgHom R S Sₚ).toLinearMap hP
  let b : Basis ι Rₚ Sₚ := (Module.Free.chooseBasis Rₚ Sₚ).reindex
    (Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hdim]))
  have hu (a : P.primeCompl) : IsUnit (Ideal.Quotient.mk (P ^ m) (a : R)) :=
    Ideal.Quotient.isUnit_mk_pow_of_notMem P a.property
  have hv (i : ι) (a : Algebra.algebraMapSubmonoid S P.primeCompl) :
      IsUnit (σ i (a : S)) := by
    obtain ⟨z, hz, he⟩ := a.property
    rw [← he, hσ]
    exact hu ⟨z, hz⟩
  let φ : Rₚ →+* R ⧸ (P ^ m) := IsLocalization.lift hu
  let τ (i : ι) : Sₚ →+* R ⧸ (P ^ m) := IsLocalization.lift (hv i)
  have ht (i : ι) : (τ i).comp (algebraMap Rₚ Sₚ) = φ := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext z
    change τ i (algebraMap Rₚ Sₚ (algebraMap R Rₚ z)) = φ (algebraMap R Rₚ z)
    rw [← IsScalarTower.algebraMap_apply R Rₚ Sₚ,
        IsScalarTower.algebraMap_apply R S Sₚ]
    unfold τ φ
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq, hσ]
  have hsurj : Function.Surjective (fun y : Sₚ => fun i => τ i y) := by
    intro y
    obtain ⟨u, rfl⟩ := hfull y
    exact ⟨algebraMap S Sₚ u, funext (fun i => IsLocalization.lift_eq (hv i) u)⟩
  have h := reduced_trace b φ τ (fun i y => DFunLike.congr_fun (ht i) y) hsurj
    (algebraMap S Sₚ x)
  rw [← Algebra.intTrace_eq_trace,
      ← Algebra.intTrace_eq_of_isLocalization R S P.primeCompl x] at h
  simpa only [τ, φ, IsLocalization.lift_eq] using h

end Dedekind

end EveryGenus37.Trace
