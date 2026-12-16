import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center

/-! Independent signs on paired slots. A single global projective kernel
is removed after imposing the positive detector. -/

namespace EveryGenus37.Trace

open scoped MatrixGroups

section Central

variable {ι J : Type*} (R : ι → Type*) [∀ i, Group (R i)] [∀ i, HasDistribNeg (R i)]

/-- One sign acts simultaneously on every slot bearing its label.
Unlabelled slots include all of the detector coordinates. -/
def signAt (A : Type*) [Group A] [HasDistribNeg A] : ℤˣ →* A where
  toFun s := if s = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp

def signs (label : ι → Option J) : (J → ℤˣ) →* ((i : ι) → R i) where
  toFun s i := match label i with
    | none => 1
    | some j => signAt (R i) (s j)
  map_one' := by funext i; cases label i <;> simp
  map_mul' a b := by funext i; rw [Pi.mul_apply]; cases label i <;> simp

theorem signs_apply (label : ι → Option J) (s : J → ℤˣ) (i : ι) :
    signs R label s i = match label i with
      | none => 1
      | some j => signAt (R i) (s j) := rfl

theorem sl_neg_ne_one {A : Type*} [CommRing A] (h : (2 : A) ≠ 0) :
    (-1 : SL(2, A)) ≠ 1 := by
  intro e
  have he : -(1 : A) = 1 := by
    have h₀ := congrArg (fun g : SL(2, A) => (g : Matrix (Fin 2) (Fin 2) A) 0 0) e
    simpa using h₀
  exact h (by rw [← one_add_one_eq_two]; exact neg_eq_iff_add_eq_zero.mp he)

theorem signAt_injective {A : Type*} [Group A] [HasDistribNeg A] (h : (-1 : A) ≠ 1) :
    Function.Injective (signAt A) := by
  intro a b hab
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [signAt, h, Ne.symm h] at hab ⊢

theorem signs_injective (label : ι → Option J)
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (-1 : R i) ≠ 1) :
    Function.Injective (signs R label) := by
  intro a b h
  funext j
  obtain ⟨i, hi, h₂⟩ := hlabel j
  have he := congrFun h i
  rw [signs_apply, signs_apply, hi] at he
  exact signAt_injective h₂ he

theorem signs_normal (label : ι → Option J) : (signs R label).range.Normal := by
  apply Subgroup.normal_of_le_center
  rintro _ ⟨s, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  funext i
  rw [Pi.mul_apply, Pi.mul_apply, signs_apply]
  cases label i with
  | none => simp
  | some j =>
    rcases Int.units_eq_one_or (s j) with e | e <;> simp [e, signAt]

theorem signs_card [Fintype J] (label : ι → Option J)
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (-1 : R i) ≠ 1) :
    Nat.card (signs R label).range = 2 ^ Fintype.card J := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (signs_injective R label hlabel)).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units_int]

end Central

section Projective

variable {G H : Type*} [Group G] [Group H]

/-- For a normal lift level L missing the nontrivial kernel element of a
double cover, projectivization divides its index by exactly two. -/
theorem projective_index (L : Subgroup G) [L.Normal] (π : G →* H)
    (hπ : Function.Surjective π) (ε : G) (hker : ∀ x, π x = 1 ↔ x = 1 ∨ x = ε)
    (he : ε ∉ L) :
    2 * (L.map π).index = L.index := by
  have hne : ε ≠ 1 := fun e => he (e.symm ▸ L.one_mem)
  have hcard : Nat.card π.ker = 2 := by
    rw [Nat.card_eq_two_iff' (1 : π.ker)]
    refine ⟨⟨ε, (hker ε).mpr (Or.inr rfl)⟩, fun h => hne (congrArg Subtype.val h), ?_⟩
    intro x hx
    exact Subtype.ext (((hker _).mp x.property).resolve_left (fun h => hx (Subtype.ext h)))
  have hd : L ⊓ π.ker = ⊥ := by
    apply bot_unique
    rintro x ⟨hx, hk⟩
    exact ((hker x).mp hk).resolve_right (fun e => he (e ▸ hx))
  have hi := Subgroup.relIndex_mul_index (show L ≤ L ⊔ π.ker from le_sup_left)
  rw [Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right,
    hd, Subgroup.relIndex_bot_left, hcard] at hi
  rw [L.index_map, π.range_eq_top_of_surjective hπ, Subgroup.index_top, mul_one]
  exact hi

variable {ι J : Type*}
    (R : ι → Type*) [∀ i, Group (R i)] [∀ i, HasDistribNeg (R i)] (label : ι → Option J)
    (red : G →* ((i : ι) → R i)) (π : G →* H)

theorem positive_detector (ε : G) (i : ι) (hi : label i = none)
    (h₂ : (-1 : R i) ≠ 1) (he : red ε i = -1) : ε ∉ (signs R label).range.comap red := by
  rintro ⟨s, hs⟩
  have h := congrFun hs i
  rw [signs_apply, hi, he] at h
  exact h₂ h.symm

/-- The actual projective index times the global sign factor divides the
full product. It is equal to that product if reduction is surjective. -/
theorem central_index [Fintype ι] [Fintype J]
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (-1 : R i) ≠ 1)
    (hπ : Function.Surjective π) (ε : G) (hker : ∀ x, π x = 1 ↔ x = 1 ∨ x = ε)
    (i : ι) (hi : label i = none) (h₂ : (-1 : R i) ≠ 1) (he : red ε i = -1) :
    let n := (((signs R label).range.comap red).map π).index
    (2 ^ Fintype.card J * (2 * n) ∣ ∏ k, Nat.card (R k)) ∧
      (Function.Surjective red → 2 ^ Fintype.card J * (2 * n) = ∏ k, Nat.card (R k)) := by
  have : (signs R label).range.Normal := signs_normal R label
  have hL := projective_index _ π hπ ε hker (positive_detector R label red ε i hi h₂ he)
  dsimp only
  rw [hL, ← signs_card R label hlabel, ← Nat.card_pi, ← (signs R label).range.card_mul_index]
  constructor
  · rw [Subgroup.index_comap]
    exact Nat.mul_dvd_mul_left _ (Subgroup.relIndex_dvd_index_of_normal _ _)
  · intro hred
    rw [Subgroup.index_comap_of_surjective _ hred]

end Projective

section SpecialLinear

variable {G H : Type*} [Group G] [Group H]

variable {ι J : Type*}
    (R : ι → Type*) [∀ i, CommRing (R i)] (label : ι → Option J)
    (red : G →* ((i : ι) → SL(2, R i))) (π : G →* H)

theorem signed_index [Fintype ι] [Fintype J]
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (2 : R i) ≠ 0)
    (hπ : Function.Surjective π) (ε : G) (hker : ∀ x, π x = 1 ↔ x = 1 ∨ x = ε)
    (i : ι) (hi : label i = none) (h₂ : (2 : R i) ≠ 0) (he : red ε i = -1) :
    let n := (((signs (fun i => SL(2, R i)) label).range.comap red).map π).index
    (2 ^ Fintype.card J * (2 * n) ∣ ∏ k, Nat.card (SL(2, R k))) ∧
      (Function.Surjective red → 2 ^ Fintype.card J * (2 * n) = ∏ k, Nat.card (SL(2, R k))) := by
  refine central_index _ label red π ?_ hπ ε hker i hi (sl_neg_ne_one h₂) he
  intro j
  obtain ⟨t, ht, hu⟩ := hlabel j
  exact ⟨t, ht, sl_neg_ne_one hu⟩

end SpecialLinear

end EveryGenus37.Trace
