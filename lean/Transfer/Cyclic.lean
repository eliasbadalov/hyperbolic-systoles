import Density.Geometry
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

open Density
open scoped commutatorElement
namespace Transfer

/-- Send the first handle generator to one modulo d. The relation is
a product of commutators, so the map is onto for every d > 0. -/
theorem handle_quotient {g d : ℕ} (hg : 0 < g) (hd : 0 < d) :
    ∃ f : SurfaceGroup g →* Multiplicative (ZMod d), Function.Surjective f := by
  let : NeZero d := ⟨hd.ne'⟩
  let a : Handle g := (⟨0,hg⟩,false)
  let b : Handle g → Multiplicative (ZMod d) := fun _ => Multiplicative.ofAdd 1
  have hr : ∀ r ∈ ({relator g} : Set (FreeGroup (Handle g))), FreeGroup.lift b r = 1 := by
    intro r h
    rw [Set.mem_singleton_iff.mp h,relator,map_list_prod]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  refine ⟨PresentedGroup.toGroup hr,fun z => ⟨PresentedGroup.of a ^ z.toAdd.val,?_⟩⟩
  rw [map_pow,PresentedGroup.toGroup.of hr]
  apply Multiplicative.toAdd.injective
  simp [b]

theorem subgroup_degree {G : Type*} [Group G] {g d : ℕ} (e : G ≃* SurfaceGroup g)
    (hg : 0 < g) (hd : 0 < d) : ∃ H : Subgroup G, H.index = d := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨f,hf⟩ := handle_quotient hg hd
  let u := f.comp e.toMonoidHom
  have hu : Function.Surjective u := hf.comp e.surjective
  refine ⟨u.ker,?_⟩
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hu,Nat.card_congr Subgroup.topEquiv.toEquiv]
  change Nat.card (ZMod d) = d
  rw [Nat.card_eq_fintype_card,ZMod.card]

end Transfer
