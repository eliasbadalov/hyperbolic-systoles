import Density.EmbeddedBall
import Density.FiniteOrder

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
namespace Density
attribute [local instance] slInvariant

/-- The quotient embeds into the cosets of the entire finite group,
even when the reduction map misses some matrices. -/
theorem signed_index_le {R : Type*} [CommRing R] [Finite R]
    {G : Type*} [Group G] (f : G →* SL(2,R))
    (S : Subgroup SL(2,R)) (h : ℕ) (hs : Nat.card S = 2^h) :
    (S.comap f).index * 2^h ≤ Nat.card R ^ 3 := by
  have he : (S.comap f).index ≤ S.index := by
    rw [S.index_comap, ← S.relIndex_top_right]
    apply Subgroup.relIndex_le_of_le_right le_top
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  rw [← hs]
  exact (Nat.mul_le_mul_right _ he).trans (S.index_mul_card.trans_le (order_upper R))

/-- Any area upper bound for a set meeting every orbit propagates to
a signed finite-index subgroup with one copy per left coset. -/
theorem cover_index {G : Type} [Group G] [Countable G] (f : G →* SL(2,ℝ))
    (H : Subgroup G) [H.FiniteIndex] {K A : Set ℍ}
    (hc : ∀ z : ℍ, ∃ g : G, f g • z ∈ K)
    (ha : IsFundamentalDomain (H.map f) A volume) :
    volume A ≤ H.index * volume K := by
  let : Countable (H.map f) := (show Set.Countable (f '' (H : Set G)) from
    (Set.to_countable _).image _).to_subtype
  let _ := Fintype.ofFinite (G ⧸ H)
  let T (q : G ⧸ H) : Set ℍ := (f q.out)⁻¹ • K
  have hC (z : ℍ) : ∃ g : H.map f, g • z ∈ ⋃ q, T q := by
    obtain ⟨g,hg⟩ := hc z
    let q : G ⧸ H := QuotientGroup.mk g
    have h : q.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    refine ⟨⟨f _, _, h,rfl⟩,Set.mem_iUnion.mpr ⟨q,f g • z,hg,?_⟩⟩
    change (f q.out)⁻¹ • (f g • z) = f (q.out⁻¹ * g) • z
    rw [map_mul, map_inv, mul_smul]
  refine (domain_le_cover ha _ hC).trans ((measure_iUnion_le T).trans ?_)
  simp only [T, measure_smul, tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Subgroup.index, Nat.card_eq_fintype_card, le_refl]

end Density
