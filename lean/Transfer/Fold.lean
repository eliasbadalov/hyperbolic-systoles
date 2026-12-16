import Transfer.Two

open Density Filter
open scoped UpperHalfPlane
namespace Transfer

/-- Data required of the two-piece sewing. The same homomorphism has
to control every short deck displacement, at every point. It does not
depend on the index or on the choice of subgroup in the lower surface. -/
def FoldBound (g : ℕ) : Prop :=
  ∀ {h : ℕ}, 0 < h → ∀ X : Surface (h+1), lowerLength g ≤ sys X →
    TwoPrep g h X →
    ∃ (Y : Surface (pairGenus h)) (f : Y.Γ →* X.Γ), Function.Surjective f ∧
      ∀ γ : Y.Γ, γ ≠ 1 → ∀ z : ℍ, dist z (γ • z) < middleLength g →
        f γ ≠ 1 ∧ ∃ w : ℍ, dist w (f γ • w) ≤ dist z (γ • z) + 4 * cutRadius (middleLength g)

theorem double_of_fold (topology : SurfaceAreaInput) (area : MarkedArea)
    {g : ℕ} (b : TwoBudget g) (fold : FoldBound g) : DoubleConstruction g := by
  intro h d hh hd hs X hx H hi hu
  obtain ⟨P⟩ := prepare_two area b hh hs X hx
  obtain ⟨Y,f,hf,hgap⟩ := fold hh X hx P
  let K := H.comap f
  have he : K.index = d := (H.index_comap_of_surjective hf).trans hi
  have hK : Gap K (middleLength g) := by
    intro γ hm hγ z
    by_contra! hsmall
    obtain ⟨hne,w,hw⟩ := hgap γ hγ z hsmall
    let u : H.map X.Γ.subtype := ⟨(f γ).val, f γ,hm,rfl⟩
    have hu' : u ≠ 1 := fun heq => hne (Subtype.ext (congrArg (fun t : H.map X.Γ.subtype => t.val) heq))
    have hb : upperLength g ≤ dist w (f γ • w) := hu u hu' w
    linarith [b.margin]
  have hpair : 2 ≤ pairGenus h := by unfold pairGenus; omega
  obtain ⟨Z,_,hZ⟩ := exact_cover topology Y (area_of_marked area hpair Y) hpair
    b.positive K hK hd (dvd_of_eq he)
  rw [← show d * (pairGenus h - 1) + 1 = 2*(d*h)+d+1 by
    rw [show pairGenus h - 1 = 2*h+1 by unfold pairGenus; omega]; ring]
  exact ⟨Z,hZ⟩

end Transfer
