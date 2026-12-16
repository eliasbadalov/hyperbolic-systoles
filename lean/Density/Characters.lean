import Density.Minimal
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace Density.GS
open Module Submodule

variable {G : Type} [Group G]

abbrev chars (G : Type) [Group G] := G →* Multiplicative F₂

def lin {M : Type} [AddCommGroup M] [Module F₂ M] (f : G → M) :
    GroupRing G →ₗ[F₂] M := (MonoidAlgebra.basis G F₂).constr F₂ f

@[simp] theorem lin_of {M : Type} [AddCommGroup M] [Module F₂ M] (f : G → M) (g : G) :
    lin f (MonoidAlgebra.of F₂ G g) = f g :=
  Basis.constr_basis _ _ _ _

@[simp] theorem aug_of (g : G) : augmentation G (MonoidAlgebra.of F₂ G g) = 1 := by
  rw [augmentation, MonoidAlgebra.lift_of]; rfl

def deriv (χ : chars G) : GroupRing G →ₗ[F₂] F₂ := lin (fun g => (χ g).toAdd)

@[simp] theorem deriv_of (χ : chars G) (g : G) :
    deriv χ (MonoidAlgebra.of F₂ G g) = (χ g).toAdd := lin_of _ _

theorem deriv_mul (χ : chars G) (x y : GroupRing G) :
    deriv χ (x*y) = augmentation G x * deriv χ y + deriv χ x * augmentation G y := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h => rw [← map_mul,deriv_of,deriv_of,deriv_of,aug_of,aug_of,map_mul,
        one_mul,mul_one,add_comm]; rfl
    | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,map_add]; ring
    | smul c a ha => rw [mul_smul_comm,map_smul,ha,map_smul,map_smul]; simp only [smul_eq_mul]; ring
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,map_add]; ring
  | smul c a ha => rw [smul_mul_assoc,map_smul,ha,map_smul,map_smul]; simp only [smul_eq_mul]; ring

abbrev indec (G : Type) [Group G] := (aug G) ⧸ augPart G (aug G)

def viaQuotient (χ : chars G) : Dual F₂ (indec G) :=
  let I := augPart G (aug G)
  let f := (deriv χ).comp ((aug G).restrictScalars F₂).subtype
  let h : I.restrictScalars F₂ ≤ LinearMap.ker f := by
    intro x hx
    change x ∈ I at hx
    refine smul_induction_on hx ?_ ?_
    · intro a ha y _
      change deriv χ (a * y.val) = 0
      rw [deriv_mul, RingHom.mem_ker.mp ha,RingHom.mem_ker.mp y.property,zero_mul,mul_zero,add_zero]
    · intro a b ha hb; exact add_mem ha hb
  ((I.restrictScalars F₂).liftQ f h).comp
    (Submodule.Quotient.restrictScalarsEquiv F₂ I).symm.toLinearMap

def delta (g : G) : aug G :=
  ⟨MonoidAlgebra.of F₂ G g - 1,RingHom.mem_ker.mpr (by rw [map_sub,aug_of,map_one,sub_self])⟩

@[simp] theorem viaQuotient_eval (χ : chars G) (g : G) :
    viaQuotient χ ((augPart G (aug G)).mkQ (delta g)) = (χ g).toAdd := by
  change deriv χ (MonoidAlgebra.of F₂ G g - 1) = _
  rw [map_sub,deriv_of,← map_one (MonoidAlgebra.of F₂ G),deriv_of,map_one]
  exact sub_zero _

theorem chars_card [Finite G] : Nat.card (chars G) ≤ 2 ^ generators G := by
  have := finite_groupRing (G := G)
  have : Finite (indec G) := Finite.of_surjective _ (augPart G (aug G)).mkQ_surjective
  have hinj : Function.Injective (viaQuotient (G := G)) := by
    intro χ ψ heq
    ext g
    apply Multiplicative.toAdd.injective
    rw [← viaQuotient_eval,← viaQuotient_eval,heq]
  have : Finite (Dual F₂ (indec G)) :=
    Finite.of_injective (fun f : Dual F₂ (indec G) => ⇑f) DFunLike.coe_injective
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Module.natCard_eq_pow_finrank (K := F₂) (V := Dual F₂ (indec G)), Subspace.dual_finrank_eq,
    show Nat.card F₂ = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]] at h
  exact h

end Density.GS
