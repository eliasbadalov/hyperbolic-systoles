import Density.Projective
import Density.Arrange
import Density.WithZeta

open NumberField Module MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane ENNReal
noncomputable section
namespace Density

/-- Missing uniformization topology and Gauss–Bonnet, independently of
any arithmetic construction. The metric and area are Mathlib's on ℍ. -/
def SurfaceAreaInput : Prop :=
  ∀ Γ : Subgroup SL(2,ℝ),
    IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) →
    (∃ t : ℝ, 0 < t ∧ ∀ γ : Γ, γ ≠ 1 → ∀ z : ℍ, t < dist z (γ • z)) →
    ∃ (g : ℕ) (A : Set ℍ), 2 ≤ g ∧ Nonempty (Γ ≃* SurfaceGroup g) ∧
      IsFundamentalDomain Γ A volume ∧ (volume A).toReal = 4 * Real.pi * ((g:ℝ)-1)

variable {E : Type} [Field E] [NumberField E]

/-- Outputs needed from a division quaternion order at its unique
split real embedding. No prime lists, tower, levels or signs occur. -/
structure FullGroup (σ : E →+* ℂ) where
  Q : Type
  [division : DivisionRing Q]
  [algebra : Algebra E Q]
  dimension : finrank E Q = 4
  units : Subgroup Qˣ
  split : units →* SL(2,ℝ)
  minus : ∃ y, split y = -1
  tr : units → 𝓞 E
  characteristic : ∀ y : units,
    (y.val:Q)^2 - algebraMap E Q (tr y:E) * (y.val:Q) + 1 = 0
  splitTrace : ∀ y, σ (tr y) = (realTrace (split y) : ℂ)
  definite : ∀ y, ∀ φ : E →+* ℂ, φ ≠ σ → ‖φ (tr y)‖ ≤ 2
  compact_cover : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ y : units, split y • z ∈ K

attribute [instance] FullGroup.division FullGroup.algebra

variable {σ : E →+* ℂ}

structure FullCovolume (o : FullGroup σ) where
  ram : Ideal (𝓞 E)
  maximal : ram.IsMaximal
  above_two : (2:𝓞 E) ∈ ram
  F : Set ℍ
  domain : IsFundamentalDomain (projective o.split).range F volume
  area : (volume F).toReal = 8 * Real.pi *
    volumeFactor (finrank ℚ E) (discr E).natAbs (dedekindZeta E 2).re ram.absNorm

structure FullReduction (o : FullGroup σ) (D : ℕ) (m : 𝓞 E) where
  R : Type
  [ring : CommRing R]
  identify : R ≃+* LevelRing D m
  reduce : o.units →* SL(2,R)
  onto : Function.Surjective reduce
  lift : ∀ y, Nonempty (Layout.Lift identify (reduce y) (o.tr y))

attribute [instance] FullReduction.ring

/-- Quaternion existence, compactness, covolume, matrix reduction and
strong approximation remain to be proved. The chosen group must work
for every nonzero level coprime to two. -/
def QuaternionInput : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Even (finrank ℚ E) →
    ∃ (σ : E →+* ℂ) (o : FullGroup σ), Nonempty (FullCovolume o) ∧
    ∀ (D : ℕ) (m : 𝓞 E), fullLevel D m ≠ 0 → IsCoprime (2:𝓞 E) (fullLevel D m) →
      Nonempty (FullReduction o D m)

omit [NumberField E] in
theorem FullGroup.injective (o : FullGroup σ) : Function.Injective o.split := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro y hy
  have ht := o.splitTrace y
  rw [MonoidHom.mem_ker.mp hy] at ht
  have hx : (o.tr y:E) = 2 := by
    apply σ.injective
    rw [map_ofNat]
    simpa [realTrace,Matrix.trace_fin_two] using ht
  have hc := o.characteristic y
  rw [hx,map_ofNat] at hc
  exact show y = 1 from Subtype.ext (Units.ext (norm_one_rigidity _ hc))

theorem FullGroup.countable (o : FullGroup σ) : Countable o.units := by
  have hd : FiniteDimensional E o.Q := .of_finrank_pos (by rw [o.dimension]; decide)
  let : Countable E := Function.Injective.countable (Module.finBasis ℚ E).equivFun.injective
  let b := Module.finBasis E o.Q
  let : Countable o.Q := Function.Injective.countable b.equivFun.injective
  exact Function.Injective.countable (f := fun y : o.units => (y.val:o.Q))
    (fun _ _ h => Subtype.ext (Units.ext h))

theorem Layout.Fits.odd_level {k : Type} [Field k] [NumberField k] [Algebra k E]
    {D : ℕ} {v : Layout k E D} {m : 𝓞 E} (h : v.Fits m) :
    IsCoprime (2:𝓞 E) (fullLevel D m) := by
  apply IsCoprime.mul_right
  · rw [v.product,Nat.cast_prod]
    apply IsCoprime.prod_right
    intro p hp
    let q : v.S := ⟨p,hp⟩
    simpa using coprime_cast (R := 𝓞 E) ((v.prime q).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (v.odd q))).symm
  obtain ⟨u,hu⟩ := h.odd
  exact ⟨-u,1,by linear_combination hu⟩

end Density
