import Density.Coinvariant

noncomputable section
namespace Density.GS
open Module Submodule

variable (G : Type) [Group G]

def generators := coinrank G (aug G)

abbrev FirstCover := Cover G (aug G) (generators G)

variable {G}
def relations (c : FirstCover G) := coinrank G (LinearMap.ker c.f)

theorem finite_groupRing [Finite G] : Finite (GroupRing G) :=
  Finite.of_injective (MonoidAlgebra.basis G F₂).equivFun
    (MonoidAlgebra.basis G F₂).equivFun.injective

theorem first_cover [Finite G] (hG : IsPGroup 2 G) :
    Nonempty (FirstCover G) := by
  have := finite_groupRing (G := G)
  exact exists_cover (aug G) hG

theorem presentation [Finite G] (hG : IsPGroup 2 G) (c : FirstCover G) :
    Nonempty (Presentation (aug G) (generators G) (relations c)) := by
  have := finite_groupRing (G := G)
  obtain ⟨r⟩ := exists_cover (LinearMap.ker c.f) hG
  have hk : LinearMap.ker ((aug G).subtype.comp c.f) = LinearMap.ker c.f := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h, map_zero]⟩
  refine ⟨(aug G).subtype.comp c.f, (LinearMap.ker c.f).subtype.comp r.f, ?_, ?_, ?_⟩
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr c.onto,
      Submodule.map_top, Submodule.range_subtype]
  · rw [hk]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (r.f y).property
    · intro hx
      obtain ⟨y, hy⟩ := r.onto ⟨x,hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  · rw [hk]
    exact c.minimal

theorem ranks [Finite G] (hG : IsPGroup 2 G) (c : FirstCover G) (hd : 2 ≤ generators G) :
    generators G ^ 2 < 4 * relations c :=
  finite_group_bound (presentation hG c).some hd

end Density.GS
