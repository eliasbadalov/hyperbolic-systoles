import EveryGenus37.BanksJoin
import EveryGenus37.BanksPiece

/-! Actual matching of two donors along any finite family of slits.
Each whole doubled circle is paired by q ↦ -q, so the tips are fixed
and the two open banks are interchanged at equal arclength parameter. -/

open Density Set
open scoped UpperHalfPlane Classical

noncomputable section
namespace EveryGenus37.Banks
open Slit

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} (hL : 0 < L)
    (ha : DisjointCuts (translates X a) L) (hb : DisjointCuts (translates Y b) L)

def sewing : Pairing ι (AddCircle L) (Piece X a L) (Piece Y b L) where
  left := edge hL ha
  right i := (edge hL hb i).comp ⟨Neg.neg, continuous_neg⟩
  left_inj := edge_injective hL ha
  right_inj := by
    intro i j x y h
    have he : edge hL hb i (-x) = edge hL hb j (-y) := h
    obtain ⟨hij, hxy⟩ := edge_injective hL hb he
    exact ⟨hij, neg_injective hxy⟩

abbrev Sewn := (sewing hL ha hb).Joined

def fromLeft : C(Sheet X a L, Sewn hL ha hb) :=
  (sewing hL ha hb).inclL.comp (down X a L)

def fromRight : C(Sheet Y b L, Sewn hL ha hb) :=
  (sewing hL ha hb).inclR.comp (down Y b L)

def seam (i : ι) : C(AddCircle L, Sewn hL ha hb) :=
  (sewing hL ha hb).inclL.comp (edge hL ha i)

theorem left_bank (i : ι) (γ : X.Γ) (u : AddCircle L) :
    fromLeft hL ha hb (boundaryMany hL ha (i,γ) u) = seam hL ha hb i u :=
  congrArg (sewing hL ha hb).inclL (down_boundary hL ha i γ u)

theorem right_bank (i : ι) (δ : Y.Γ) (u : AddCircle L) :
    fromRight hL ha hb (boundaryMany hL hb (i,δ) (-u)) = seam hL ha hb i u :=
  (congrArg (sewing hL ha hb).inclR (down_boundary hL hb i δ (-u))).trans
    ((sewing hL ha hb).seam i u).symm

theorem seam_injective {i j : ι} {u v : AddCircle L}
    (h : seam hL ha hb i u = seam hL ha hb j v) : i = j ∧ u = v :=
  edge_injective hL ha ((sewing hL ha hb).inclL_injective h)

theorem left_eq (x y : Sheet X a L) :
    fromLeft hL ha hb x = fromLeft hL ha hb y ↔ ∃ γ : X.Γ, deck X a L γ y = x :=
  (sewing hL ha hb).inclL_injective.eq_iff.trans (down_eq X a L x y)

theorem right_eq (x y : Sheet Y b L) :
    fromRight hL ha hb x = fromRight hL ha hb y ↔ ∃ δ : Y.Γ, deck Y b L δ y = x :=
  (sewing hL ha hb).inclR_injective.eq_iff.trans (down_eq Y b L x y)

theorem opposite_eq (x : Sheet X a L) (y : Sheet Y b L) :
    fromLeft hL ha hb x = fromRight hL ha hb y ↔
      ∃ (i : ι) (u : AddCircle L) (γ : X.Γ) (δ : Y.Γ),
        x = boundaryMany hL ha (i,γ) u ∧ y = boundaryMany hL hb (i,δ) (-u) := by
  constructor
  · intro h
    obtain ⟨i,u,hx,hy⟩ := (sewing hL ha hb).overlap.mp h
    obtain ⟨γ,hγ⟩ := (down_eq X a L x (boundaryMany hL ha (i,1) u)).mp hx
    obtain ⟨δ,hδ⟩ := (down_eq Y b L y (boundaryMany hL hb (i,1) (-u))).mp hy
    rw [deck_boundary, mul_one] at hγ hδ
    exact ⟨i,u,γ,δ,hγ.symm,hδ.symm⟩
  · rintro ⟨i,u,γ,δ,rfl,rfl⟩
    exact (left_bank hL ha hb i γ u).trans (right_bank hL ha hb i δ u).symm

theorem sewn_cases (z : Sewn hL ha hb) :
    (∃ x, fromLeft hL ha hb x = z) ∨ ∃ y, fromRight hL ha hb y = z := by
  rcases (sewing hL ha hb).cases z with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
    exact Or.inl ⟨x, rfl⟩
  · obtain ⟨y,rfl⟩ := Quotient.mk_surjective y
    exact Or.inr ⟨y, rfl⟩

theorem sewn_compact : CompactSpace (Sewn hL ha hb) := by
  let : Fact (0 < L) := ⟨hL⟩
  infer_instance

theorem sewn_t2 [Finite ι] : T2Space (Sewn hL ha hb) := by
  let : Fact (0 < L) := ⟨hL⟩
  infer_instance

end EveryGenus37.Banks
