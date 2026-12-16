import Transfer.Principal
import Mathlib.RingTheory.Coprime.Basic

noncomputable section
open Density.Quat
namespace Transfer.Congruence

variable {R : Type} [CommRing R] {a b t p : R}

def slope (x : principal a b t) : Q a b := (mem.mp x.property).choose

theorem spec (x : principal a b t) : x.val.val = 1 + t • slope x :=
  (mem.mp x.property).choose_spec

variable [IsDomain R]

theorem cancel (ht : t ≠ 0) {x y : Q a b} (he : t • x = t • y) : x = y := by
  apply QuaternionAlgebra.ext
  · exact mul_left_cancel₀ ht (congrArg QuaternionAlgebra.re he)
  · exact mul_left_cancel₀ ht (congrArg QuaternionAlgebra.imI he)
  · exact mul_left_cancel₀ ht (congrArg QuaternionAlgebra.imJ he)
  · exact mul_left_cancel₀ ht (congrArg QuaternionAlgebra.imK he)

theorem slope_mul (ht : t ≠ 0) (x y : principal a b t) :
    slope (x*y) = slope x + slope y + t • (slope x * slope y) := by
  apply cancel ht
  apply add_left_cancel (a := (1 : Q a b))
  rw [← spec]
  change x.val.val * y.val.val = _
  rw [spec,spec,add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,smul_add,smul_add]
  abel

theorem slope_one (a b : R) (ht : t ≠ 0) :
    slope (1 : principal a b t) = 0 := by
  apply cancel ht
  rw [smul_zero]
  exact add_left_cancel ((spec (1 : principal a b t)).symm.trans (add_zero _).symm)

theorem scalar_zero (ht : t ≠ 0) (hp : p ∣ t) (ho : IsCoprime p 2)
    (x : principal a b t) : p ∣ (slope x).re := by
  have he := norm_one x.val
  rw [spec,norm_expansion,add_eq_left] at he
  have hz := (mul_eq_zero.mp he).resolve_left ht
  apply ho.dvd_of_dvd_mul_left
  rw [eq_neg_of_add_eq_zero_left hz]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hp _)

abbrev Triple (p : R) := Residue p × Residue p × Residue p

/-- Only the three imaginary coordinates survive to first order.
No condition on splitting of the quaternion algebra at p is used. -/
def layer (a b : R) (ht : t ≠ 0) (hp : p ∣ t) :
    principal a b t →* Multiplicative (Triple p) where
  toFun x := Multiplicative.ofAdd (red p (slope x).imI,red p (slope x).imJ,red p (slope x).imK)
  map_one' := by
    rw [slope_one _ _ ht]
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [slope_mul ht,red_zero.mpr hp]

theorem ker_layer (a b : R) (ht : t ≠ 0) (hp : p ∣ t) (ho : IsCoprime p 2) :
    (layer a b ht hp).ker = (principal a b (t*p)).subgroupOf (principal a b t) := by
  ext x
  rw [MonoidHom.mem_ker,Subgroup.mem_subgroupOf,mem]
  change Multiplicative.ofAdd (_,_,_) = (1 : Multiplicative (Triple p)) ↔ _
  rw [← Multiplicative.toAdd.injective.eq_iff]
  change (_,_,_) = (0,0,0) ↔ _
  simp only [Prod.mk.injEq,red_zero]
  rw [spec]
  constructor
  · rintro ⟨hi,hj,hk⟩
    obtain ⟨w,hw⟩ := scalar_zero ht hp ho x
    obtain ⟨i,hi⟩ := hi
    obtain ⟨j,hj⟩ := hj
    obtain ⟨k,hk⟩ := hk
    refine ⟨⟨w,i,j,k⟩,?_⟩
    rw [mul_smul]
    exact congrArg (fun z : Q a b => 1 + t • z) (QuaternionAlgebra.ext hw hi hj hk)
  · rintro ⟨z,hz⟩
    rw [mul_smul] at hz
    rw [cancel ht (add_left_cancel hz)]
    exact ⟨⟨z.imI,rfl⟩,⟨z.imJ,rfl⟩,⟨z.imK,rfl⟩⟩

/-- Divisibility for any starting subgroup is essential when the
image of the signed congruence reduction need not be surjective. -/
theorem step_dvd (H : Subgroup (Ones a b)) (ht : t ≠ 0) (hp : p ∣ t)
    (ho : IsCoprime p 2) (hh : H ≤ principal a b t) :
    (principal a b (t*p)).relIndex H ∣ (Nat.card (Residue p))^3 := by
  rw [← Subgroup.relIndex_subgroupOf hh,← ker_layer a b ht hp ho,Subgroup.relIndex_ker]
  apply dvd_trans (Subgroup.card_subgroup_dvd_card _)
  change Nat.card (Triple p) ∣ _
  rw [Triple,Nat.card_prod,Nat.card_prod]
  exact dvd_of_eq (by ring)

end Transfer.Congruence
