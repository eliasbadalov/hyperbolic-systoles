import Transfer.Room
import Transfer.Sew.GluingPreparation

open Density MeasureTheory Real SystolicGrowth.Sewn
open scoped UpperHalfPlane ENNReal
namespace Transfer

def MarkedArea : Prop :=
  ∀ {g : ℕ}, 2 ≤ g → ∀ X : ClosedHyperbolicSurface g,
    covolume X.deckGroup ℍ volume = ENNReal.ofReal (4 * π * ((g:ℝ)-1))

def PreparedChain : Prop :=
  ∀ {C : ℝ} {g n : ℕ}, 0 < n → ∀ (h : Fin n → ℕ)
    (X : ∀ i, ClosedHyperbolicSurface (h i)), (∑ i, h i) = g →
    ExerciseGluingPreparation C g n h X →
    ∃ Y : ClosedHyperbolicSurface g, targetSystole C g ≤ Y.systole

/-- Select both centers on each given quotient. The separation concerns
every translate of the second center. -/
theorem prepare (area : MarkedArea) {g n : ℕ} (h : Fin n → ℕ) (L : ℝ)
    (hL : 0 < L) (hs : 2 * cutRadius (2 * L) + L/2 ≤ (7/10 : ℝ) * log g)
    (hh : ∀ i, 2 ≤ h i) (ha : ∀ i, exp (14/15 * log g) ≤ (h i : ℝ) - 1)
    (X : ∀ i, Surface (h i))
    (hl : ∀ i, 2 * (cutRadius (2 * L) + L/2) < sys (X i)) :
    Nonempty (ExerciseGluingPreparation (shift g L) g n h (fun i => toChain (X i))) := by
  have hr : 0 < cutRadius (2 * L) := Real.arsinh_pos_iff.mpr (by positivity)
  have hv (i : Fin n) : volume (Metric.ball UpperHalfPlane.I (2 * cutRadius (2 * L) + L/2)) <
      covolume (toChain (X i)).deckGroup ℍ volume := by
    rw [area (hh i)]
    exact room hL hs (ha i) _
  choose z hz using fun i =>
    (toChain (X i)).exists_orbit_separated_center_of_volume_lt_covolume _ _ (hv i)
  refine ⟨⟨by simpa using hL,hh,?_,?_,fun i => (UpperHalfPlane.I,z i),?_⟩⟩
  · intro i
    rw [shift_target,sys_to]
    linarith [hl i]
  · intro i
    simpa only [gluingEmbeddedRadius,shift_radius,shift_depth,sys_to] using hl i
  · intro i
    simp only [gluingSeparationRadius,shift_radius,shift_depth]
    exact hz i

theorem chain_of_prepared (area : MarkedArea) (join : PreparedChain) : ChainSewing := by
  intro g n h L hn hsum hL hs hh ha X hl
  obtain ⟨P⟩ := prepare area h L hL hs hh ha X hl
  obtain ⟨Y,hY⟩ := join hn h (fun i => toChain (X i)) hsum P
  rw [shift_target] at hY
  exact ⟨fromChain Y,hY⟩

end Transfer
