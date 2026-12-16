import EveryGenus37.SlitSector
import EveryGenus37.SlitJoined
import EveryGenus37.SlitLocal
import EveryGenus37.ConformalSegment

/-!
A regular chart may be developed in a single sheet, or in two sheets
above and below the diameter. A tip chart is developed on each closed
half by a square followed by the disk embedding.
-/

open Density Set Metric
open scoped UpperHalfPlane unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit
open Banks Conformal

variable {Z : Type} [TopologicalSpace Z] {L : ℝ} {p q r : ℕ} {X : Surface p} {Y : Surface q}
    {a u : Fin (r+1) → Frames} {J : Fin (r+1) × AddCircle L → Z}
    {P : SheetMap X a true J} {Q : SheetMap Y u false J}
    {e : OpenPartialHomeomorph Z ℂ} {V T : Set ℂ} {R B : ℝ}

def Sector (P : SheetMap X a true J) (Q : SheetMap Y u false J)
    (e : OpenPartialHomeomorph Z ℂ) (T : Set ℂ) (m : ℕ) : Prop :=
  ∃ w s b, Develops P.send e T w s b m ∨ Develops Q.send e T w s b m

private theorem one_sector {m : ℕ} (dev : Sector P Q e T m)
    (hV : Convex ℝ V) (hv : V ⊆ T) (ht : V ⊆ e.target) (hB : 0 ≤ B)
    (cost : ∀ w s b, ∀ x ∈ V, ∀ y ∈ V, eVariationOn (fun t : I =>
       diskPoint w s b (((1-(t:ℝ)) • x + (t:ℝ) • y)^m)) univ ≤ ENNReal.ofReal (B * dist x y)) :
    Chords (rawSteps P Q) e V B := by
  intro x hx y hy
  obtain ⟨w,s,b,h|h⟩ := dev
  · exact sector_chord (P := P) h hV hv ht hB (fun _ _ _ _ k => k) hx hy (cost w s b x hx y hy)
  · exact sector_chord (P := Q) h hV hv ht hB (fun _ _ _ _ k => k) hx hy (cost w s b x hx y hy)

private theorem regular_sector (dev : Sector P Q e T 1) (hV : Convex ℝ V)
    (hv : V ⊆ T) (ht : V ⊆ e.target) (hr : e.target ⊆ ball (0:ℂ) 1)
    (hB : 0 ≤ B) (hb : ∀ z ∈ V, diskDensity z ≤ B) : Chords (rawSteps P Q) e V B :=
  one_sector dev hV hv ht hB (fun w s b _ hx _ hy => by
    simpa only [pow_one] using disk_segment w s b hV (ht.trans hr) hx hy hb)

private theorem tip_sector (dev : Sector P Q e T 2) (hV : Convex ℝ V)
    (hv : V ⊆ T) (ht : V ⊆ e.target) (hr : e.target ⊆ ball (0:ℂ) 1)
    (hB : 0 ≤ B) (hb : ∀ z ∈ V, coneDensity z ≤ B) : Chords (rawSteps P Q) e V B :=
  one_sector dev hV hv ht hB (fun w s b _ hx _ hy => cone_segment w s b hV (ht.trans hr) hx hy hb)

private theorem split_linear {l : ℂ →L[ℝ] ℝ} (hV : Convex ℝ V)
    {D : Edges (@id Z)}
    (hs : ∀ b : Bool, ∀ W : Set ℂ, Convex ℝ W → W ⊆ V →
      (∀ z ∈ W, if b then 0 ≤ l z else l z ≤ 0) → Chords D e W B) : Chords D e V B := by
  apply chords_split hV l.continuous
  · refine hs true _ (hV.inter ?_) inter_subset_left (fun z hz => hz.2)
    exact convex_halfSpace_ge (f := l) ⟨map_add l,map_smul l⟩ 0
  · refine hs false _ (hV.inter ?_) inter_subset_left (fun z hz => hz.2)
    exact convex_halfSpace_le (f := l) ⟨map_add l,map_smul l⟩ 0

theorem regular_chart (ht : e.target = ball (0:ℂ) R) (hr : R ≤ 1)
    (dev : Sector P Q e e.target 1 ∨ ∀ b, Sector P Q e (semi R b) 1) :
    DensityChords (rawSteps P Q) e diskDensity := by
  intro V B hV hv hB hb
  have hu : e.target ⊆ ball (0:ℂ) 1 := ht ▸ ball_subset_ball hr
  rcases dev with dev | dev
  · exact regular_sector dev hV hv hv hu hB hb
  refine split_linear (l := Complex.imCLM) hV ?_
  intro b W hW hw hs
  exact regular_sector (dev b) hW (fun z hz => ⟨ht ▸ hv (hw hz),hs z hz⟩)
    (hw.trans hv) hu hB (fun z hz => hb z (hw hz))

theorem tip_chart (ht : e.target = ball (0:ℂ) R) (hr : R ≤ 1)
    (dev : Sector P Q e e.target 2 ∨ ∀ b, Sector P Q e (semi R b) 2) :
    DensityChords (rawSteps P Q) e coneDensity := by
  intro V B hV hv hB hb
  have hu : e.target ⊆ ball (0:ℂ) 1 := ht ▸ ball_subset_ball hr
  rcases dev with dev | dev
  · exact tip_sector dev hV hv hv hu hB hb
  refine split_linear (l := Complex.imCLM) hV ?_
  intro b W hW hw hs
  exact tip_sector (dev b) hW (fun z hz => ⟨ht ▸ hv (hw hz),hs z hz⟩)
    (hw.trans hv) hu hB (fun z hz => hb z (hw hz))

end EveryGenus37.Slit

