import EveryGenus37.BanksAction
import Mathlib.Topology.Covering.Quotient

/-! The cut donor is the compact quotient of the simultaneous cut
upstairs by the original deck action. Its bank circles are embedded. -/

open Density Set
open scoped UpperHalfPlane Classical

noncomputable section
namespace EveryGenus37.Banks
open Slit

variable {p : ℕ} {ι : Type} (X : Surface p) (a : ι → Frames) (L : ℝ)

theorem cut_closed [Fact (0 < L)] (w : Frames) : IsClosed (Cut w L) := by
  have hr : Continuous (fun x : ℍ × AddCircle L => (w⁻¹ • x.1).re) :=
    UpperHalfPlane.continuous_re.comp (continuous_fst.const_smul w⁻¹)
  have hp : Continuous (fun x : ℍ × AddCircle L => (param w L x.1 : AddCircle L)) :=
    (wrap L).continuous.comp ((param_continuous w L).comp continuous_fst)
  exact ((isClosed_le continuous_const hr).inter (isClosed_eq continuous_snd hp)).union
    ((isClosed_le hr continuous_const).inter (isClosed_eq continuous_snd hp.neg))

theorem many_closed [Fact (0 < L)] (W : ι → Frames) : IsClosed (Many W L) := by
  unfold Many
  rw [ofPred_forall]
  exact isClosed_iInter fun i => (cut_closed L (W i)).preimage
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

scoped instance sheetLocal [Fact (0 < L)] : LocallyCompactSpace (Sheet X a L) :=
  (many_closed L (translates X a)).locallyCompactSpace

scoped instance sheetProper : ProperlyDiscontinuousSMul X.Γ (Sheet X a L) where
  finite_disjoint_inter_image := by
    intro K H hK hH
    let f := fun x : Sheet X a L => x.val.1
    have hf : Continuous f := continuous_fst.comp continuous_subtype_val
    have : ProperlyDiscontinuousSMul X.Γ ℍ :=
      inferInstanceAs (ProperlyDiscontinuousSMul (base X).deckGroup ℍ)
    refine (finite_disjoint_inter_image (Γ := X.Γ) (hK.image hf) (hH.image hf)).subset ?_
    rintro γ ⟨x, ⟨y,hy,rfl⟩, hx⟩
    exact ⟨f (γ • y), ⟨f y, mem_image_of_mem f hy, rfl⟩, mem_image_of_mem f hx⟩

abbrev Piece := MulAction.orbitRel.Quotient X.Γ (Sheet X a L)

def down : C(Sheet X a L, Piece X a L) :=
  ⟨Quotient.mk (MulAction.orbitRel X.Γ _), continuous_quotient_mk'⟩

theorem down_deck (γ : X.Γ) (x : Sheet X a L) :
    down X a L (deck X a L γ x) = down X a L x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, rfl⟩)

theorem down_eq (x y : Sheet X a L) :
    down X a L x = down X a L y ↔ ∃ γ : X.Γ, deck X a L γ y = x :=
  Quotient.eq'.trans MulAction.orbitRel_apply

theorem down_covering [Fact (0 < L)] : IsQuotientCoveringMap (down X a L) X.Γ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

scoped instance pieceCompact [Fact (0 < L)] : CompactSpace (Piece X a L) := by
  obtain ⟨K,hK,hc⟩ := (base X).exists_compact_covering
  let T : Set (Sheet X a L) := Subtype.val ⁻¹' (K ×ˢ univ)
  have ht : IsCompact T := (many_closed L (translates X a)).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage (hK.prod isCompact_univ)
  have hu : down X a L '' T = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
    obtain ⟨γ,hγ⟩ := hc x.val.1
    exact ⟨deck X a L γ x, ⟨hγ, mem_univ _⟩, down_deck _ _ _ γ x⟩
  exact ⟨hu ▸ ht.image (down X a L).continuous⟩

variable {X a L}

theorem boundary_injective {W : ι → Frames} [DecidableEq ι] (hL : 0 < L)
    (hd : DisjointCuts W L) {i j : ι} {q r : AddCircle L}
    (h : boundaryMany hL hd i q = boundaryMany hL hd j r) : i = j ∧ q = r := by
  have hq (u : AddCircle L) : ‖u‖ ∈ Icc 0 (L / 2) :=
    ⟨norm_nonneg _, by simpa only [abs_of_pos hL] using
      AddCircle.norm_le_half_period L (x := u) hL.ne'⟩
  have hij : i = j := by
    by_contra hn
    exact hd i j hn _ (hq q) _ (hq r) (congrArg (fun x : Many W L => x.val.1) h)
  subst j
  exact ⟨rfl, (boundary_coord hL hd i q).symm.trans
    ((congrArg (fun x : Many W L => x.val.2 i) h).trans (boundary_coord hL hd i r))⟩

def edge (hL : 0 < L) (hd : DisjointCuts (translates X a) L) (i : ι) :
    C(AddCircle L, Piece X a L) :=
  (down X a L).comp (boundaryMany hL hd (i,1))

theorem down_boundary (hL : 0 < L) (hd : DisjointCuts (translates X a) L)
    (i : ι) (γ : X.Γ) (q : AddCircle L) :
    down X a L (boundaryMany hL hd (i,γ) q) = edge hL hd i q := by
  have h := down_deck X a L γ (boundaryMany hL hd (i,1) q)
  rw [deck_boundary, mul_one] at h
  exact h

theorem edge_injective (hL : 0 < L) (hd : DisjointCuts (translates X a) L)
    {i j : ι} {q r : AddCircle L} (h : edge hL hd i q = edge hL hd j r) :
    i = j ∧ q = r := by
  obtain ⟨γ, he⟩ := (down_eq X a L _ _).mp h
  rw [deck_boundary] at he
  obtain ⟨hi, hq⟩ := boundary_injective hL hd he
  exact ⟨congrArg Prod.fst hi.symm, hq.symm⟩

end EveryGenus37.Banks
