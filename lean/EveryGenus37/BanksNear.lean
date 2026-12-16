import EveryGenus37.BanksSew
import EveryGenus37.BanksAxis
import EveryGenus37.BanksHalf

/-! Local separation of the chosen lift of a slit from all other cuts.
Neighborhoods in the sewn space can be tested on the two cut lifts. -/

open Density Set Filter Metric
open scoped UpperHalfPlane Classical Topology
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ}

theorem clear_near {W : ι → Frames} (sep : Spaced W L) {i : ι}
    {t : ℝ} (ht : t ∈ Icc 0 (L/2)) {z : ℍ}
    (hd : dist z (path (W i) t) < L / 16) : clear W L i z := by
  intro j hji s hs he
  have h := sep j i hji s hs t ht
  rw [← he] at h
  linarith [dist_nonneg (x := z) (y := path (W i) t)]

theorem down_near (hX : L ≤ sys X) {w : ℍ} {x y : Sheet X a L}
    (hx : dist x.val.1 w < L/16) (hy : dist y.val.1 w < L/16)
    (he : down X a L x = down X a L y) : x = y := by
  obtain ⟨γ,rfl⟩ := (down_eq X a L x y).mp he
  by_cases h : γ = 1
  · rw [h,deck_one]
  have hl := Transfer.lower hX γ h y.val.1
  rw [deck_fst] at hx
  linarith [dist_triangle_right y.val.1 (γ • y.val.1) w, dist_nonneg (x := y.val.1) (y := w)]

theorem down_nhds {U : Set (Piece X a L)} {x : Sheet X a L}
    (h : down X a L ⁻¹' U ∈ 𝓝 x) : U ∈ 𝓝 (down X a L x) := by
  have ho : IsOpenMap (down X a L) := MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  exact mem_of_superset (ho.image_mem_nhds h) (image_preimage_subset _ _)

section
variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [CompactSpace A] [CompactSpace B]

theorem Pairing.joined_nhds (P : Pairing ι C A B) [T2Space P.Joined] {z : P.Joined}
    {U : Set P.Joined}
    (hl : ∀ x, P.inclL x = z → P.inclL ⁻¹' U ∈ 𝓝 x)
    (hr : ∀ y, P.inclR y = z → P.inclR ⁻¹' U ∈ 𝓝 y) :
    U ∈ 𝓝 z := by
  have h₁ := P.inclL.continuous.isClosedMap.eventually_nhds_fiber
    (p := fun x => P.inclL x ∈ U) z hl
  have h₂ := P.inclR.continuous.isClosedMap.eventually_nhds_fiber
    (p := fun y => P.inclR y ∈ U) z hr
  refine (h₁.and h₂).mono fun u h => ?_
  rcases P.cases u with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact h.1 x rfl
  · exact h.2 y rfl

end

theorem seam_nhds [Finite ι] {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    (i : ι) (u : AddCircle L) {U : Set (Sewn hL ha hb)}
    (hl : fromLeft hL ha hb ⁻¹' U ∈ 𝓝 (boundaryMany hL ha (i,1) u))
    (hr : fromRight hL ha hb ⁻¹' U ∈ 𝓝 (boundaryMany hL hb (i,1) (-u))) :
    U ∈ 𝓝 (seam hL ha hb i u) := by
  let : Fact (0 < L) := ⟨hL⟩
  apply (sewing hL ha hb).joined_nhds
  · intro x hx
    have he : x = edge hL ha i u := (sewing hL ha hb).inclL_injective hx
    rw [he]
    exact down_nhds (x := boundaryMany hL ha (i,1) u) hl
  · intro y hy
    have he : y = edge hL hb i (-u) :=
      (sewing hL ha hb).inclR_injective (hy.trans ((sewing hL ha hb).seam i u))
    rw [he]
    exact down_nhds (x := boundaryMany hL hb (i,1) (-u)) hr

end EveryGenus37.Banks
