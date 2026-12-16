import Density.Stages
import Density.TraceLink
import Density.Volume
import Mathlib.NumberTheory.NumberField.DedekindZeta

open NumberField Module Real
open scoped NumberField MatrixGroups UpperHalfPlane
namespace Density

variable {a : ℕ} {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E]
  [Algebra k E]

abbrev LevelRing (D : ℕ) (m : 𝓞 E) := 𝓞 E ⧸ levelIdeal D m

set_option maxRecDepth 4096 in
/-- Sufficient outputs of the quaternion construction. These are obligations,
not inferred facts about a general division ring. We require only the data
consumed by the reduction; maximality, local splittings and strong
approximation are possible tools for constructing them. -/
structure SignedOrder (s : Primes.Lists a) (σ : E →+* ℂ) (m : 𝓞 E)
    (H : ℕ → Subgroup (E ≃ₐ[k] E)) where
  Q : Type
  [division : DivisionRing Q]
  [algebra : Algebra E Q]
  dimension : finrank E Q = 4
  units : Subgroup Qˣ
  split : units →* SL(2,ℝ)
  R : Type
  [levelRing : CommRing R]
  identify : R ≃+* LevelRing s.level m
  reduce : units →* SL(2, R)
  onto : Function.Surjective reduce
  signs : Subgroup SL(2, R)
  h : ℕ
  count : 4*h = finrank ℚ E * U
  signs_card : Nat.card signs = 2^h
  compact_cover : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ y : units, split y • z ∈ K
  local_trace : ∀ y : units, reduce y ∈ signs →
    ∃ u : TraceData s σ m H (split y),
      (y.val:Q)^2 - algebraMap E Q (u.x:E) * (y.val:Q) + 1 = 0

attribute [instance] SignedOrder.division SignedOrder.algebra SignedOrder.levelRing

variable {s : Primes.Lists a} {σ : E →+* ℂ} {m : 𝓞 E}
    {H : ℕ → Subgroup (E ≃ₐ[k] E)}

def SignedOrder.signed (o : SignedOrder s σ m H) := o.signs.comap o.reduce
def SignedOrder.image (o : SignedOrder s σ m H) := o.signed.map o.split

/-- Unproved marking and genus normalization for the signed group.
The area formula is expressed after cancellation of the projective
factor of two. This asks for the actual finite ramified prime. -/
structure GenusData (o : SignedOrder s σ m H) where
  ram : Ideal (𝓞 E)
  maximal : ram.IsMaximal
  above_two : (2:𝓞 E) ∈ ram
  genus : ℕ
  genus_ge : 2 ≤ genus
  marking : o.image ≃* SurfaceGroup genus
  area : (genus:ℝ)-1 =
    volumeFactor (finrank ℚ E) (discr E).natAbs (dedekindZeta E 2).re ram.absNorm *
      o.signed.index

def ZetaInput : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E],
    1 ≤ (dedekindZeta E 2).re ∧ (dedekindZeta E 2).re ≤ 2^finrank ℚ E

/-- Remaining joint existence problem. The class m₀ is chosen before the
box argument. One must realize the signed order and its marking for every
nonzero level in that coset satisfying the indicated size conditions. -/
def ArithmeticInput : Prop :=
  ∀ (a : ℕ) (s : Primes.Lists a) (k : Type) [Field k] [NumberField k]
    (T : Finset ℕ), SuitableBase a s k T →
    ∀ (E : Type) [Field E] [NumberField E] [Algebra k E] [IsTotallyReal E] [IsGalois k E],
    Even (finrank ℚ E) → differentIdeal (𝓞 k) (𝓞 E) = ⊤ →
    (discr E).natAbs ≤ 2^(C*finrank ℚ E) → (∀ p ∈ s.all, MarkedSplit k E p) →
    ∀ H : ℕ → Subgroup (E ≃ₐ[k] E), H 0 = ⊥ →
    (∀ j ≤ r, Nat.card (H j) = 2^j) → (∀ j < r, H j ≤ H (j+1)) →
    (∀ j ≤ r, finrank (IntermediateField.fixedField (H j)) E = 2^j) →
    ∃ (σ : E →+* ℂ) (m₀ : 𝓞 E), ∀ m : 𝓞 E,
      2 * (s.level : 𝓞 E)^2 ∣ m-m₀ → ValidLevel σ s.level m →
      ∃ o : SignedOrder s σ m H, Nonempty (GenusData o)

end Density
