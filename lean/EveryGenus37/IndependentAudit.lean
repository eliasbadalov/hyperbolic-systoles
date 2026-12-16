import EveryGenus37.Conclusion
import EveryGenus37.ExpandedAudit

/-!
Exact statement and axiom checks for the every-genus theorem. The
integer theorem below is a definitional restatement. The second proof
uses the two-way readback that was proved independently of the result.
-/

open scoped MatrixGroups UpperHalfPlane
namespace EveryGenus37.Audit

theorem integer_every_genus :
    ∃ g₀ : ℕ, ∀ g : ℤ, max (2 : ℤ) (g₀ : ℤ) ≤ g →
      ∃ X : Density.Surface g.toNat,
        Density.sys X > ((4 : ℝ) / 3 + 37 / 10000) * Real.log (g : ℝ) :=
  EveryGenus37.every_genus

theorem marked_quotient_every_genus :
    ∃ g₀ : ℕ, ∀ g : ℤ, max (2 : ℤ) (g₀ : ℤ) ≤ g →
      ∃ n : ℕ, (n : ℤ) = g ∧ 2 ≤ n ∧
      ∃ Γ : Subgroup SL(2, ℝ),
        IsDiscrete (Γ : Set SL(2, ℝ)) ∧
        ProperlyDiscontinuousSMul Γ ℍ ∧
        (∀ γ : Γ, Isometry (fun z : ℍ => γ • z)) ∧
        (∀ γ : Γ, ∀ z : ℍ, γ • z = z → γ = 1) ∧
        (∃ γ : Γ, γ ≠ 1) ∧
        IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) ∧
        ConnectedSpace (MulAction.orbitRel.Quotient Γ ℍ) ∧
        Nonempty (Γ ≃* PresentedGroup
          ({(List.ofFn fun i : Fin n =>
            FreeGroup.of (i,false) * FreeGroup.of (i,true) *
              (FreeGroup.of (i,false))⁻¹ * (FreeGroup.of (i,true))⁻¹).prod} :
            Set (FreeGroup (Fin n × Bool)))) ∧
        sInf {t : ℝ | ∃ γ : Γ, γ ≠ 1 ∧ ∃ z : ℍ, t = dist z (γ • z)} >
          ((4 : ℝ) / 3 + 37 / 10000) * Real.log (g : ℝ) :=
  expanded_readback.mp EveryGenus37.every_genus

#check EveryGenus37.every_genus
#print EveryGenus37.every_genus
#print EveryGenus37.Target
#print Density.Surface
#print Density.sys
#print Density.displacements
#print Density.SurfaceGroup
#print Density.Handle
#print Density.relator
#print commutatorElement
#print PresentedGroup
#print MulAction.orbitRel.Quotient

#check integer_readback
#check metric_readback
#check action_readback
#check expanded_readback
#check integer_every_genus
#check marked_quotient_every_genus

#print axioms EveryGenus37.every_genus
#print axioms EveryGenus37.Target
#print axioms Density.Surface
#print axioms Density.sys
#print axioms Density.displacements
#print axioms Density.SurfaceGroup
#print axioms Density.relator
#print axioms integer_readback
#print axioms metric_readback
#print axioms action_readback
#print axioms expanded_readback
#print axioms integer_every_genus
#print axioms marked_quotient_every_genus

end EveryGenus37.Audit
