import Density.Capitulate
import Density.CountClasses

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M]

namespace Quad
variable (q : Quad k M) [IsGalois k M]

theorem finiteW [IsTotallyReal k] : Finite q.W := by
  have hs : sq (𝓞 k)ˣ ≤ q.data.n.range := by
    rintro _ ⟨a,rfl⟩
    exact ⟨q.data.j a,q.data.nj a⟩
  exact Subgroup.index_ne_zero_iff_finite.mp
    (ne_zero_of_dvd_ne_zero (by rw [square_index]; positivity) (Subgroup.index_dvd_of_le hs))

theorem cap_lower [IsTotallyReal k] [IsTotallyReal M]
    (hu : differentIdeal (𝓞 k) (𝓞 M) = ⊤) :
    2 * Nat.card q.W ≤ Nat.card (extend k M).ker := by
  have ht : Nat.card q.T = 2 * Nat.card q.W := q.index_units
  rw [← ht]
  choose I c v h using q.cap_witness hu
  have hk (x : q.T) : ClassGroup.mk0 (I x) ∈ (extend k M).ker := by
    rw [MonoidHom.mem_ker,extend_mk,ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨c x,(h x).1⟩⟩
  apply Nat.card_le_card_of_injective (fun x : q.T =>
    (⟨ClassGroup.mk0 (I x),hk x⟩ : (extend k M).ker))
  intro x y he
  obtain ⟨hi,hc,hv,hx⟩ := h x
  obtain ⟨hj,_,hw,hy⟩ := h y
  exact hx.symm.trans ((q.cap_same hi hj hc hv hw (congrArg Subtype.val he)).trans hy)

end Quad
end Density.Norms
