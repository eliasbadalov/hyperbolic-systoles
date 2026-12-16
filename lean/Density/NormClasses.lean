import Density.UnitData
import Mathlib.RingTheory.ClassGroup.ExtendedHom

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M]

abbrev Id (K : Type) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰
abbrev Cl (K : Type) [Field K] [NumberField K] := ClassGroup (𝓞 K)

theorem id_ne {K : Type} [Field K] [NumberField K] (I : Id K) : I.val ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero.mp I.prop

def extId (M : Type) [Field M] [NumberField M] [Algebra k M] (I : Id k) : Id M :=
  ⟨I.val.map (algebraMap (𝓞 k) (𝓞 M)), mem_nonZeroDivisors_iff_ne_zero.mpr
    (mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp (id_ne I))⟩

def extend (k M : Type) [Field k] [Field M] [NumberField k] [NumberField M] [Algebra k M] :
    Cl k →* Cl M :=
  ClassGroup.map (algebraMap (𝓞 k) (𝓞 M)) (FaithfulSMul.algebraMap_injective _ _)

theorem extend_mk (I : Id k) : extend k M (ClassGroup.mk0 I) = ClassGroup.mk0 (extId M I) :=
  ClassGroup.map_mk0 _ _ I

def rel (k : Type) [Field k] [NumberField k] [Algebra k M] : Id M →* Id k where
  toFun I := ⟨Ideal.relNorm (𝓞 k) I.val,mem_nonZeroDivisors_iff_ne_zero.mpr
    (mt Ideal.relNorm_eq_bot_iff.mp (id_ne I))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem norm_compat {I J : Id M} (he : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (rel k I) = ClassGroup.mk0 (rel k J) := by
  obtain ⟨x,y,hx,hy,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp he
  have hn := congrArg (Ideal.relNorm (𝓞 k) (S := 𝓞 M)) h
  rw [map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton] at hn
  exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨_,_,mt Algebra.intNorm_eq_zero.mp hx,
    mt Algebra.intNorm_eq_zero.mp hy,hn⟩

def chooseId {K : Type} [Field K] [NumberField K] (x : Cl K) : Id K :=
  (ClassGroup.mk0_surjective x).choose

theorem choose_eq {K : Type} [Field K] [NumberField K] (x : Cl K) :
    ClassGroup.mk0 (chooseId x) = x := (ClassGroup.mk0_surjective x).choose_spec

def normCl (k M : Type) [Field k] [Field M] [NumberField k] [NumberField M] [Algebra k M] :
    Cl M →* Cl k where
  toFun x := ClassGroup.mk0 (rel k (chooseId x))
  map_one' := by
    rw [norm_compat (J := (1 : Id M)) (by rw [choose_eq,map_one]),map_one,map_one]
  map_mul' x y := by
    rw [norm_compat (J := chooseId x * chooseId y) (by rw [choose_eq,map_mul,choose_eq,choose_eq]),
      map_mul,map_mul]

theorem norm_mk (I : Id M) : normCl k M (ClassGroup.mk0 I) = ClassGroup.mk0 (rel k I) :=
  norm_compat (choose_eq _)

namespace Quad
variable (q : Quad k M)

omit [NumberField k] [NumberField M] in
theorem act_inj : Function.Injective (act q.tau) := fun _ _ h =>
  RingOfIntegers.ext (q.tau.injective (congrArg (fun x : 𝓞 M => (x:M)) h))

def twistId (I : Id M) : Id M :=
  ⟨q.tau • I.val,mem_nonZeroDivisors_iff_ne_zero.mpr
    (mt (Ideal.map_eq_bot_iff_of_injective q.act_inj).mp (id_ne I))⟩

def twist : Cl M →* Cl M := ClassGroup.map (act q.tau) q.act_inj

omit [NumberField k] in
theorem twist_mk (I : Id M) : q.twist (ClassGroup.mk0 I) = ClassGroup.mk0 (q.twistId I) :=
  ClassGroup.map_mk0 _ _ I

def diff : Cl M →* Cl M := MonoidHom.id _ / q.twist

theorem norm_twist (x : Cl M) : normCl k M (q.twist x) = normCl k M x := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective x
  rw [q.twist_mk,norm_mk,norm_mk]
  let _ : SMulCommClass (M ≃ₐ[k] M) (𝓞 k) (𝓞 M) := ⟨by
    intro g a x
    rw [Algebra.smul_def,Algebra.smul_def,smul_mul']
    exact congrArg (· * (g • x)) (Tower.act_fix g a)⟩
  exact congrArg ClassGroup.mk0 (Subtype.ext (Ideal.relNorm_smul (𝓞 k) q.tau I.val))

theorem diff_le : q.diff.range ≤ (normCl k M).ker := by
  rintro _ ⟨x,rfl⟩
  change normCl k M (x / q.twist x) = 1
  rw [map_div,q.norm_twist,div_self']

end Quad
end Density.Norms
