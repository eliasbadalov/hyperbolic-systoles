import EveryGenus37.TraceIndex
import EveryGenus37.TraceQuatLift

/-! Signed levels in the explicit order (-1,b). These statements do
not require the reductions to be split or jointly surjective. -/

namespace EveryGenus37.Trace

open Density.Quat

noncomputable section

variable {R : Type} [CommRing R] {ι J : Type*} (I : ι → Ideal R) (b : R)

abbrev localOnes (i : ι) :=
  Ones (Ideal.Quotient.mk (I i) (-1)) (Ideal.Quotient.mk (I i) b)

def simultaneous : Ones (-1 : R) b →* ((i : ι) → localOnes I b i) :=
  MonoidHom.pi (fun i => reduceOnes (Ideal.Quotient.mk (I i)) (-1) b)

theorem simultaneous_minus (i : ι) : simultaneous I b (-1) i = -1 := by
  apply Subtype.ext
  change changeRing (Ideal.Quotient.mk (I i)) (-1) b (-1) = -1
  exact (map_neg (changeRing (Ideal.Quotient.mk (I i)) (-1) b) 1).trans
    (congrArg Neg.neg (map_one _))

theorem local_minus_ne_one (i : ι) (hi : (2 : R) ∉ I i) :
    (-1 : localOnes I b i) ≠ 1 := by
  intro h
  have e : (-1 : R ⧸ I i) = 1 := congrArg (fun x : localOnes I b i => x.val.re) h
  apply hi
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat, ← one_add_one_eq_two]
  exact neg_eq_iff_add_eq_zero.mp e

def orderLevel (label : ι → Option J) : Subgroup (Ones (-1 : R) b) :=
  (signs (localOnes I b) label).range.comap (simultaneous I b)

theorem detector_exclusion (label : ι → Option J) (i : ι) (hi : label i = none)
    (h₂ : (2 : R) ∉ I i) : -1 ∉ orderLevel I b label :=
  positive_detector (localOnes I b) label (simultaneous I b) (-1) i hi
    (local_minus_ne_one I b i h₂) (simultaneous_minus I b i)

theorem order_index [Fintype ι] [Fintype J] (label : ι → Option J)
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (2 : R) ∉ I i) :
    2 ^ Fintype.card J * (orderLevel I b label).index ∣
      ∏ i, Nat.card (Ones (-1 : R ⧸ I i) (Ideal.Quotient.mk (I i) b)) := by
  have hl (j : J) : ∃ i, label i = some j ∧ (-1 : localOnes I b i) ≠ 1 := by
    obtain ⟨i, hi, h₂⟩ := hlabel j
    exact ⟨i, hi, local_minus_ne_one I b i h₂⟩
  have : (signs (localOnes I b) label).range.Normal := signs_normal _ _
  have hc : (∏ i, Nat.card (Ones (-1 : R ⧸ I i) (Ideal.Quotient.mk (I i) b))) =
      Nat.card ((i : ι) → localOnes I b i) := by
    rw [Nat.card_pi]
    simp only [localOnes, map_neg, map_one]
  rw [hc, ← signs_card _ _ hl, ← (signs (localOnes I b) label).range.card_mul_index,
    orderLevel, Subgroup.index_comap]
  exact Nat.mul_dvd_mul_left _ (Subgroup.relIndex_dvd_index_of_normal _ _)

theorem projective_order_index [Fintype ι] [Fintype J] (label : ι → Option J)
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (2 : R) ∉ I i)
    (i : ι) (hi : label i = none) (h₂ : (2 : R) ∉ I i)
    {H : Type*} [Group H] (π : Ones (-1 : R) b →* H)
    (hπ : Function.Surjective π) (hker : ∀ x, π x = 1 ↔ x = 1 ∨ x = -1) :
    2 ^ Fintype.card J * (2 * ((orderLevel I b label).map π).index) ∣
      ∏ j, Nat.card (Ones (-1 : R ⧸ I j) (Ideal.Quotient.mk (I j) b)) := by
  have : (signs (localOnes I b) label).range.Normal := signs_normal _ _
  have : (orderLevel I b label).Normal := Subgroup.normal_comap (simultaneous I b)
  rw [projective_index _ π hπ _ hker (detector_exclusion I b label i hi h₂)]
  exact order_index I b label hlabel

end

end EveryGenus37.Trace
