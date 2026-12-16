import Density.QDefinite
import Density.QUnits
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

open NumberField Module Matrix
open scoped NumberField MatrixGroups
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [IsTotallyReal E]

abbrev realPlace (σ : E →+* ℂ) : E →+* ℝ := (IsTotallyReal.complexEmbedding_isReal σ).embedding

abbrev evalInt (σ : E →+* ℂ) : 𝓞 E →+* ℝ := (realPlace σ).comp (algebraMap (𝓞 E) E)

structure Signature (σ : E →+* ℂ) (a b : 𝓞 E) : Prop where
  other : ∃ τ : E →+* ℂ, τ ≠ σ
  split : 0 < evalInt σ b
  definite : ∀ τ : E →+* ℂ, τ ≠ σ → evalInt τ a < 0 ∧ evalInt τ b < 0

variable {σ : E →+* ℂ} {a b : 𝓞 E}

abbrev rational (a b : 𝓞 E) := Q (a:E) (b:E)

abbrev Signature.div (s : Signature σ a b) : DivisionRing (rational a b) :=
  division (realPlace s.other.choose) (s.definite _ s.other.choose_spec).1
    (s.definite _ s.other.choose_spec).2

theorem Signature.eqn (s : Signature σ a b) :
    Real.sqrt (evalInt σ b) ^ 2 - evalInt σ a * (0:ℝ)^2 = evalInt σ b := by
  rw [Real.sq_sqrt s.split.le,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]

def Signature.action (s : Signature σ a b) : Ones a b →* SL(2,ℝ) :=
  rep (evalInt σ) s.eqn

def orderUnits (a b : 𝓞 E) := (intoUnits (algebraMap (𝓞 E) E) a b).range

def identify (a b : 𝓞 E) : Ones a b ≃* orderUnits a b :=
  MonoidHom.ofInjective (into_injective (FaithfulSMul.algebraMap_injective _ _))

omit [IsTotallyReal E] in
theorem identify_val (x : Ones a b) :
    ((identify a b x).val : rational a b) = changeRing (algebraMap (𝓞 E) E) a b x.val :=
  rfl

omit [IsTotallyReal E] in
theorem order_char (x : Ones a b) :
    ((identify a b x).val : rational a b)^2 -
      algebraMap E (rational a b) ((2*x.val.re : 𝓞 E):E) *
      ((identify a b x).val : rational a b) + 1 = 0 := by
  let f := algebraMap (𝓞 E) E
  have hc := charpoly (changeRing f a b x.val)
  rw [nrd_change,norm_one,map_one,map_one] at hc
  have ht : ((2*x.val.re : 𝓞 E):E) = 2*(changeRing f a b x.val).re := by
    change f (2*x.val.re) = 2 * f x.val.re
    rw [map_mul,map_ofNat]
  rw [identify_val,ht]
  exact hc

theorem Signature.trace (s : Signature σ a b) (x : Ones a b) :
    σ (↑(2*x.val.re : 𝓞 E) : E) = ((Matrix.trace (s.action x).val : ℝ) : ℂ) := by
  rw [action,rep_trace]
  exact ((IsTotallyReal.complexEmbedding_isReal σ).coe_embedding_apply _).symm

theorem Signature.bound (s : Signature σ a b) (x : Ones a b) (τ : E →+* ℂ) (ht : τ ≠ σ) :
    ‖τ (↑(2*x.val.re : 𝓞 E) : E)‖ ≤ 2 := by
  rw [← (IsTotallyReal.complexEmbedding_isReal τ).coe_embedding_apply,
    Complex.norm_real,Real.norm_eq_abs]
  have hb := definite_trace (realPlace τ) (a := (a:E)) (b := (b:E))
    (s.definite τ ht).1 (s.definite τ ht).2
    (changeRing (algebraMap (𝓞 E) E) a b x.val) (coeff_norm _ x)
  change |realPlace τ (algebraMap (𝓞 E) E (2*x.val.re))| ≤ 2
  rw [map_mul,map_ofNat]
  exact hb

end Density.Quat
