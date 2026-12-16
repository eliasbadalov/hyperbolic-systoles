import Density.Poly.TwoOpenCoverVanKampen
import Density.Poly.TwoOpenCoverFundamentalGroup
import Mathlib.GroupTheory.PresentedGroup

open Set SystolicGrowth
open scoped ContinuousMap
noncomputable section
namespace Density.Fill

variable {X : Type} [TopologicalSpace X]

def includeLeft (U V : Set X) : C(↥(U ∩ V), U) :=
  ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩

def includeRight (U V : Set X) : C(↥(U ∩ V), V) :=
  ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtype_val.subtype_mk _⟩

def inside (U : Set X) : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩

/-- Van Kampen for a puncture with a specified peripheral generator.
The relation is read by the given free presentation at the overlap basepoint. -/
theorem fill {U V : Set X} (ho : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    (hp : IsPathConnected U) (hq : IsPathConnected V) (hi : IsPathConnected (U ∩ V))
    (x : ↥(U ∩ V)) (ht : Subsingleton (FundamentalGroup V (includeRight U V x)))
    {ι : Type} (e : FundamentalGroup U (includeLeft U V x) ≃* FreeGroup ι)
    (z : FundamentalGroup (↥(U ∩ V)) x)
    (hz : ∀ w : FundamentalGroup (↥(U ∩ V)) x, ∃ n : ℤ, z^n = w)
    (r : FreeGroup ι) (hr : e (FundamentalGroup.map (includeLeft U V) x z) = r) :
    Nonempty (FundamentalGroup X x.val ≃* PresentedGroup ({r} : Set _)) := by
  let l := FundamentalGroup.map (includeLeft U V) x
  let k := FundamentalGroup.map (includeRight U V) x
  let u := FundamentalGroup.map (inside U) (includeLeft U V x)
  let v := FundamentalGroup.map (inside V) (includeRight U V x)
  have he (w : FundamentalGroup (↥(U ∩ V)) x) : u (l w) = v (k w) := by
    obtain ⟨w⟩ := w
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective w
    rfl
  have hs : Function.Surjective u := by
    apply MonoidHom.range_eq_top.mp
    refine fundamentalGroup_subgroup_eq_top_of_two_open_cover ho hv hc hp hq hi
      x.property.1 x.property.2 _ le_rfl ?_
    rintro _ ⟨y,rfl⟩
    change v y ∈ u.range
    rw [ht.elim y 1,map_one]
    exact u.range.one_mem
  let p := u.comp e.symm.toMonoidHom
  have hp1 : p r = 1 := by
    change u (e.symm r) = 1
    change e (l z) = r at hr
    rw [← hr,e.symm_apply_apply,he,ht.elim (k z) 1,map_one]
    rfl
  let P := ({r} : Set (FreeGroup ι))
  have hn : Subgroup.normalClosure P ≤ p.ker :=
    Subgroup.normalClosure_le_normal fun w h => MonoidHom.mem_ker.mpr
      (by rw [show w = r from h,hp1])
  let j : PresentedGroup P →* FundamentalGroup X x.val := QuotientGroup.lift _ p hn
  have hj (t : FreeGroup ι) : j (PresentedGroup.mk P t) = u (e.symm t) := rfl
  have hjs : Function.Surjective j := by
    intro γ
    obtain ⟨y,rfl⟩ := hs γ
    exact ⟨PresentedGroup.mk P (e y),by rw [hj,e.symm_apply_apply]⟩
  let f := (PresentedGroup.mk P).comp e.toMonoidHom
  have hf : f.comp l = (1 : FundamentalGroup V (includeRight U V x) →* PresentedGroup P).comp k := by
    apply MonoidHom.ext
    intro w
    obtain ⟨n,rfl⟩ := hz w
    change PresentedGroup.mk P (e (l (z^n))) = 1
    change e (l z) = r at hr
    rw [map_zpow,map_zpow,map_zpow,hr,PresentedGroup.one_of_mem (show r ∈ P from rfl),one_zpow]
  obtain ⟨d,hd,_⟩ := exists_fundamentalGroup_hom_of_two_open_cover ho hv hc hp hq hi x f
    (1 : FundamentalGroup V (includeRight U V x) →* PresentedGroup P) hf
  have hleft : Function.LeftInverse d j := by
    intro w
    obtain ⟨t,rfl⟩ := PresentedGroup.mk_surjective P w
    rw [hj]
    have hl : d (u (e.symm t)) = PresentedGroup.mk P (e (e.symm t)) :=
      DFunLike.congr_fun hd (e.symm t)
    rw [hl,e.apply_symm_apply]
  exact ⟨(MulEquiv.ofBijective j ⟨hleft.injective,hjs⟩).symm⟩

end Density.Fill
