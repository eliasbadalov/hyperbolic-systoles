import EveryGenus37.Statement

/-!
Independent readback of the pinned goal in the integer index and in the
marked Poincaré quotient model. The index of the relator is proved equal
to the original integer. Proper discontinuity and nontriviality are also
checked. This file uses no part of the proposed construction.
-/

open scoped MatrixGroups UpperHalfPlane
namespace EveryGenus37.Audit

theorem integer_readback : Target = (∃ g₀ : ℕ, ∀ g : ℤ, max (2 : ℤ) (g₀ : ℤ) ≤ g →
      ∃ X : Density.Surface g.toNat,
        Density.sys X > ((4 : ℝ) / 3 + 37 / 10000) * Real.log (g : ℝ)) := rfl

theorem metric_readback (z w : ℍ) :
    dist z w = 2 * Real.arsinh (dist (z : ℂ) (w : ℂ) / (2 * Real.sqrt (z.im * w.im))) :=
  UpperHalfPlane.dist_eq z w

theorem action_readback (γ : SL(2, ℝ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) :=
  UpperHalfPlane.coe_specialLinearGroup_apply γ z

private theorem exists_nonidentity {n : ℕ} (X : Density.Surface n) (h : 0 < Density.sys X) :
    ∃ γ : X.Γ, γ ≠ 1 := by
  by_contra hn
  have he : Density.displacements X = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨γ,hγ,_⟩
    exact hn ⟨γ,hγ⟩
  rw [Density.sys, he, Real.sInf_empty] at h
  exact lt_irrefl _ h

theorem expanded_readback : Target ↔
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
          ((4 : ℝ) / 3 + 37 / 10000) * Real.log (g : ℝ) := by
  constructor
  · rintro ⟨g₀,H⟩
    refine ⟨g₀, fun g hg => ?_⟩
    obtain ⟨X,hX⟩ := H g hg
    have h₂ : (2 : ℤ) ≤ g := (le_max_left _ _).trans hg
    have he : (g.toNat : ℤ) = g := Int.toNat_of_nonneg (by omega)
    have hn : 2 ≤ g.toNat := by omega
    have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ g by omega)
    have hc : 0 ≤ ((4 : ℝ) / 3 + 37 / 10000) * Real.log (g : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg hg')
    let : DiscreteTopology X.Γ := X.discrete.to_subtype
    exact ⟨g.toNat, he, hn, X.Γ, X.discrete, inferInstance,
      fun γ => isometry_smul ℍ γ.val, X.free, exists_nonidentity X (hc.trans_lt hX),
      X.compact, X.connected, ⟨X.marking⟩, hX⟩
  · rintro ⟨g₀,H⟩
    refine ⟨g₀, fun g hg => ?_⟩
    obtain ⟨n,rfl,_,Γ,hd,_,_,hf,_,hc,hcon,⟨hmark⟩,hs⟩ := H g hg
    rw [Int.toNat_natCast]
    exact ⟨⟨Γ,hd,hf,hc,hcon,hmark⟩,hs⟩

#check integer_readback
#check metric_readback
#check action_readback
#check expanded_readback
#print axioms integer_readback
#print axioms metric_readback
#print axioms action_readback
#print axioms expanded_readback

end EveryGenus37.Audit
