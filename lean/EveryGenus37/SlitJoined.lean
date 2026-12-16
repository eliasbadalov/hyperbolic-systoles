import EveryGenus37.SlitRaw
import EveryGenus37.SlitSpan
import EveryGenus37.BanksSew

/-!
The actual deck and bank quotients meet exactly along the specified seam
circles. Consequently the word contraction applies to arbitrary finite
piecewise paths lifted from these sheets, with arbitrary endpoints,
including interior vertices, seams, and tips.
-/

open Density Set
open scoped UpperHalfPlane Classical
noncomputable section
namespace EveryGenus37.Slit
open Banks

variable {Z : Type} [TopologicalSpace Z] {L : ℝ} {p q r : ℕ} {X : Surface p} {Y : Surface q}
  {a u : Fin (r+1) → Frames} {J : Fin (r+1) × AddCircle L → Z}

def rawSteps (P : SheetMap X a true J) (Q : SheetMap Y u false J) : Edges (@id Z)
  | true => P.Step
  | false => Q.Step

set_option maxHeartbeats 500000 in
theorem raw_contracts (hx : L ≤ sys X) (hy : L ≤ sys Y)
    (matchup : Matched X Y L (fun i => path (a i)) (fun i => path (u i)))
    (P : SheetMap X a true J) (Q : SheetMap Y u false J)
    (hp : P.Fibers) (hq : Q.Fibers)
    (meet : ∀ y, y ∈ range P.send → y ∈ range Q.send → y ∈ range J)
    (n : ℕ) : Contracts (rawSteps P Q) L n := by
  refine contracts_of_junctions ?_ ?_ ?_ ?_ (seam_contracts hx hy matchup P Q) n
  · intro b x y z f g d e hf hg
    cases b
    · exact SheetMap.step_merge hq hf hg
    · exact SheetMap.step_merge hp hf hg
  · intro b c x y z f g d e hf hg ne
    cases b <;> cases c
    · contradiction
    · exact meet y (SheetMap.start (P := P) hg) (SheetMap.finish (P := Q) hf)
    · exact meet y (SheetMap.finish (P := P) hf) (SheetMap.start (P := Q) hg)
    · contradiction
  · intro b x y f d hf
    cases b
    · exact SheetMap.step_arc hq hf
    · exact SheetMap.step_arc hp hf
  · intro b x f d hf hd
    cases b
    · exact SheetMap.step_solo hy hq hf hd
    · exact SheetMap.step_solo hx hp hf hd

variable (hL : 0 < L) (sa : Spaced (translates X a) L) (su : Spaced (translates Y u) L)

abbrev JoinedSpace :=
  Sewn hL (disjoint_of_spaced hL sa) (disjoint_of_spaced hL su)

def joins (x : Fin (r+1) × AddCircle L) : JoinedSpace hL sa su :=
  seam hL (disjoint_of_spaced hL sa) (disjoint_of_spaced hL su) x.1 x.2

def leftMap : SheetMap X a true (joins hL sa su) where
  positive := hL
  spaced := sa
  send := fromLeft hL (disjoint_of_spaced hL sa) (disjoint_of_spaced hL su)
  agree := left_bank hL (disjoint_of_spaced hL sa) (disjoint_of_spaced hL su)

def rightMap : SheetMap Y u false (joins hL sa su) where
  positive := hL
  spaced := su
  send := fromRight hL (disjoint_of_spaced hL sa) (disjoint_of_spaced hL su)
  agree := right_bank hL (disjoint_of_spaced hL sa) (disjoint_of_spaced hL su)

def joinedSteps : Edges (@id (JoinedSpace hL sa su)) :=
  rawSteps (leftMap hL sa su) (rightMap hL sa su)

theorem joined_contracts (hx : L ≤ sys X) (hy : L ≤ sys Y)
    (matchup : Matched X Y L (fun i => path (a i)) (fun i => path (u i)))
    (n : ℕ) : Contracts (joinedSteps hL sa su) L n := by
  let ha := disjoint_of_spaced hL sa
  let hu := disjoint_of_spaced hL su
  intro z f d word len
  refine raw_contracts hx hy matchup (leftMap hL sa su) (rightMap hL sa su)
    (left_eq hL ha hu) (right_eq hL ha hu) ?_ n word len
  rintro _ ⟨x,rfl⟩ ⟨y,hy'⟩
  obtain ⟨i,z,γ,_,hx',_⟩ := (opposite_eq hL ha hu x y).mp hy'.symm
  subst x
  exact ⟨(i,z),(left_bank hL ha hu i γ z).symm⟩

end EveryGenus37.Slit

