import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

open Module Submodule
noncomputable section
namespace Density.GS

variable (F : Type) [Field F] {A : Type} [Ring A] [Algebra F A]

def dim {M : Type} [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
    (U : Submodule A M) := finrank F (U.restrictScalars F)

theorem rank_formula {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] [FiniteDimensional F V] (f : V →ₗ[F] W)
    (T : Submodule F V) :
    finrank F (T.map f) + finrank F (LinearMap.ker f ⊓ T : Submodule F V) = finrank F T := by
  have h := (f.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have he : (LinearMap.ker f).comap T.subtype = (LinearMap.ker f ⊓ T).comap T.subtype := by
    ext x
    simp
  rw [he, (comapSubtypeEquivOfLe (show LinearMap.ker f ⊓ T ≤ T from inf_le_right)).finrank_eq] at h
  exact h

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module A V] [Module A W] [Module F V] [Module F W] [IsScalarTower F A V]
    [IsScalarTower F A W] [FiniteDimensional F V]

theorem map_dim (f : V →ₗ[A] W) (T : Submodule A V) :
    dim F (T.map f) + dim F (LinearMap.ker f ⊓ T) = dim F T := by
  have h := rank_formula F (f.restrictScalars F) (T.restrictScalars F)
  rw [LinearMap.ker_restrictScalars, ← Submodule.restrictScalars_inf,
    ← Submodule.restrictScalars_map] at h
  exact h

theorem rank_dim (f : V →ₗ[A] W) :
    dim F (LinearMap.range f) + dim F (LinearMap.ker f) = finrank F V := by
  have h := (f.restrictScalars F).finrank_range_add_finrank_ker
  rw [LinearMap.range_restrictScalars, LinearMap.ker_restrictScalars] at h
  exact h

theorem mono_dim {S T : Submodule A V} (h : S ≤ T) : dim F S ≤ dim F T :=
  Submodule.finrank_mono (show S.restrictScalars F ≤ T.restrictScalars F from h)

def layer (I : Ideal A) (d : ℕ) : Submodule A (Fin d → A) := I • (⊤ : Submodule A (Fin d → A))

theorem layer_mem {I : Ideal A} [I.IsTwoSided] {d : ℕ} {x : Fin d → A} :
    x ∈ layer I d ↔ ∀ i, x i ∈ I := by
  constructor
  · have h : layer I d ≤ Submodule.pi Set.univ (fun _ => I) := by
      refine Submodule.smul_le.mpr fun r hr v _ => Submodule.mem_pi.mpr fun i _ => ?_
      exact I.mul_mem_right (v i) hr
    exact fun hx i => Submodule.mem_pi.mp (h hx) i (Set.mem_univ i)
  · intro hx
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have he : (Pi.single i (x i) : Fin d → A) = x i • Pi.single i 1 := by
      ext j
      by_cases h : j = i <;> simp [h]
    rw [he]
    exact Submodule.smul_mem_smul (hx i) Submodule.mem_top

theorem layer_dim [FiniteDimensional F A] (I : Ideal A) [I.IsTwoSided] (d : ℕ) :
    dim F (layer I d) = d * dim F I := by
  let e : ((layer I d).restrictScalars F) ≃ₗ[F] (Fin d → I.restrictScalars F) :=
    { toFun := fun x i => ⟨x.val i, layer_mem.mp x.prop i⟩
      invFun := fun y => ⟨fun i => (y i).val, layer_mem.mpr (fun i => (y i).prop)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold dim
  rw [e.finrank_eq, finrank_pi_fintype]
  simp

end Density.GS
