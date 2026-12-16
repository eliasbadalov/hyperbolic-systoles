import Density.UnitSquares
import Density.NormPrinciple
import Mathlib.NumberTheory.NumberField.Norm

open Module NumberField
open scoped NumberField
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M] [IsGalois k M]

structure Quad (k M : Type) [Field k] [Field M] [Algebra k M] where
  degree : finrank k M = 2
  tau : M ≃ₐ[k] M
  nontrivial : tau ≠ 1

namespace Quad
variable (q : Quad k M)

theorem cases (g : M ≃ₐ[k] M) : g = 1 ∨ g = q.tau := by
  obtain ⟨_,_,h⟩ := (Nat.card_eq_two_iff' (1 : M ≃ₐ[k] M)).mp
    ((IsGalois.card_aut_eq_finrank k M).trans q.degree)
  exact or_iff_not_imp_left.mpr (fun hg => (h g hg).trans (h q.tau q.nontrivial).symm)

theorem tau_sq : q.tau * q.tau = 1 := by
  have h : q.tau ^ Nat.card (M ≃ₐ[k] M) = 1 := pow_card_eq_one'
  rwa [IsGalois.card_aut_eq_finrank,q.degree,pow_two] at h

theorem act_twice (x : M) : q.tau (q.tau x) = x := by
  change (q.tau * q.tau) x = _
  rw [q.tau_sq]; rfl

theorem norm_formula (x : M) : algebraMap k M (Algebra.norm k x) = x*q.tau x := by
  classical
  have h : (Finset.univ : Finset (M ≃ₐ[k] M)) = {1,q.tau} := by
    ext g
    simp [q.cases g]
  rw [Algebra.norm_eq_prod_automorphisms,h,Finset.prod_pair q.nontrivial.symm]
  rfl

def conj : (𝓞 M)ˣ →* (𝓞 M)ˣ := Units.map (act q.tau).toMonoidHom

theorem fix_int (b : 𝓞 M) (hb : act q.tau b = b) :
    ∃ a : 𝓞 k, algebraMap (𝓞 k) (𝓞 M) a = b := by
  apply Algebra.IsInvariant.isInvariant (G := M ≃ₐ[k] M) b
  intro g
  rcases q.cases g with rfl|rfl
  · exact one_smul _ _
  · exact hb

theorem fix_unit (x : (𝓞 M)ˣ) : q.conj x = x ↔
    ∃ y : (𝓞 k)ˣ, Units.map (algebraMap (𝓞 k) (𝓞 M)).toMonoidHom y = x := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := q.fix_int x (congrArg Units.val hx)
    obtain ⟨b,hb⟩ := q.fix_int (↑(x⁻¹) : 𝓞 M)
      (congrArg Units.val (show q.conj x⁻¹ = x⁻¹ by rw [map_inv,hx]))
    have hm : a*b = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 M)
      rw [map_mul,ha,hb,map_one,Units.mul_inv]
    exact ⟨⟨a,b,hm,(mul_comm _ _).trans hm⟩,Units.ext ha⟩
  rintro ⟨y,rfl⟩
  exact Units.ext (Tower.act_fix q.tau y)

def data : UnitData (𝓞 k)ˣ (𝓞 M)ˣ where
  j := Units.map (algebraMap (𝓞 k) (𝓞 M)).toMonoidHom
  n := Units.map (RingOfIntegers.norm k)
  s := q.conj
  inj := fun _ _ h => Units.ext (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 M)
    (congrArg Units.val h))
  fixed := q.fix_unit
  norm := by
    intro x
    apply Units.ext
    apply RingOfIntegers.ext
    exact q.norm_formula (x.val:M)
  invol := fun x => Units.ext (RingOfIntegers.ext (q.act_twice (x.val:M)))
  torsion := by
    intro x hx
    rcases unit_sign M hx with rfl|rfl
    · exact map_one _
    · apply Units.ext
      change act q.tau (-1) = -1
      rw [map_neg,map_one]
  signs := two_signs k

theorem index_units [IsTotallyReal k] [IsTotallyReal M] :
    q.data.delta.range.index = 2 * q.data.n.range.index := by
  apply q.data.unit_index
  · rw [square_index,square_index,← pow_mul,← finrank_mul_finrank ℚ k M,q.degree]
  rw [square_index]
  positivity

end Quad
end Density.Norms
