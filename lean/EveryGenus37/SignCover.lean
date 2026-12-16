import EveryGenus37.TraceIndex
import EveryGenus37.Assembly

open Density Transfer
open scoped MatrixGroups UpperHalfPlane
namespace EveryGenus37
open Trace

section
variable {ι J : Type*} [Fintype ι] [Fintype J] (R : ι → Type*)
    [∀ i, Group (R i)] [∀ i, HasDistribNeg (R i)] [∀ i, Finite (R i)]
    (label : ι → Option J)

theorem signed_degree {G : Type*} [Group G] (red : G →* ((i : ι) → R i))
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (-1 : R i) ≠ 1) :
    let H := (signs R label).range.comap red
    let d := (∏ i, Nat.card (R i)) / 2 ^ Fintype.card J
    0 < d ∧ H.index ∣ d ∧ 2 ^ Fintype.card J * d = ∏ i, Nat.card (R i) := by
  let S := (signs R label).range
  have : S.Normal := signs_normal R label
  have hpos : 0 < S.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have h : 2 ^ Fintype.card J * S.index = ∏ i, Nat.card (R i) := by
    rw [← signs_card R label hlabel, ← Nat.card_pi]
    exact S.card_mul_index
  dsimp only
  rw [← h,Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨hpos,?_,rfl⟩
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal _ _

/-- The base is already a marked, torsion-free subgroup. Thus all
congruences are counted on that subgroup with no projective correction. -/
theorem signed_cover {B : ℕ} {L : ℝ} (hB : 0 < B) (hL : 0 < L)
    (X : Surface (B+1)) (red : X.Γ →* ((i : ι) → R i))
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (-1 : R i) ≠ 1)
    (gap : ∀ x : X.Γ, (∃ s, signs R label s = red x) →
      x ≠ 1 → ∀ z : ℍ, L ≤ dist z (x • z)) :
    let d := (∏ i, Nat.card (R i)) / 2 ^ Fintype.card J
    0 < d ∧ 2 ^ Fintype.card J * d = (∏ i, Nat.card (R i)) ∧
      ∃ Y : Surface (d * B + 1), L ≤ sys Y := by
  obtain ⟨hd,hi,he⟩ := signed_degree R label red hlabel
  have hg : 2 ≤ B+1 := by omega
  obtain ⟨Y,_,hy⟩ := exact_cover surface_area X (area_of_marked sewn_area hg X)
    hg hL ((signs R label).range.comap red) gap hd hi
  change L ≤ sys Y at hy
  exact ⟨hd,he,Y,hy⟩

end
end EveryGenus37
