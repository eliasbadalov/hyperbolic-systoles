import Density.Prescribed

open NumberField Module
open scoped NumberField
namespace Density.Norms

/-- Index inequality for the relative norm on ordinary ideal classes. -/
def IndexBound : Prop :=
  ∀ (k M : Type) [Field k] [Field M] [NumberField k] [NumberField M] [Algebra k M]
    [IsTotallyReal k] [IsTotallyReal M] [IsGalois k M],
    finrank k M = 2 → differentIdeal (𝓞 k) (𝓞 M) = ⊤ → (normCl k M).range.index ≤ 2

theorem principle_of_index (hb : IndexBound) : Tower.NormPrinciple := by
  intro k M kf mf kn mn ma kt mt mg hd hu a ha hi
  obtain ⟨I,hI⟩ := hi
  obtain ⟨τ,hτ,_⟩ := (Nat.card_eq_two_iff' (1 : M ≃ₐ[k] M)).mp
    ((IsGalois.card_aut_eq_finrank k M).trans hd)
  let q : Quad k M := ⟨hd,τ,hτ⟩
  obtain ⟨z,hz,h⟩ := q.prescribed hu (hb k M hd hu) a ha I hI
  refine ⟨z,hz,fun g hg => ?_⟩
  rw [(q.cases g).resolve_left hg,mul_comm,← q.norm_formula,h]

end Density.Norms
