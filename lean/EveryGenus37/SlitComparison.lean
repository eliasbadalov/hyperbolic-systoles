import EveryGenus37.SlitPattern
import EveryGenus37.SlitSys
import EveryGenus37.ConformalChange

/-!
Reduction of the marked length comparison to the chart developments
and the pointwise pullback law. The same budget is available before
identifying the deck group's abstract presentation or genus.
-/

open Density Set Metric
open scoped UpperHalfPlane
noncomputable section
namespace EveryGenus37.Slit
open Banks Conformal

variable {Z : Type} [TopologicalSpace Z] {L : ℝ} {p q r : ℕ} {X : Surface p} {Y : Surface q}
    {a u : Fin (r+1) → Frames} {J : Fin (r+1) × AddCircle L → Z}

def Layout (P : SheetMap X a true J) (Q : SheetMap Y u false J)
    (e : OpenPartialHomeomorph Z ℂ) (R : ℝ) (m : ℕ) : Prop :=
  (m = 1 ∨ m = 2) ∧ (Sector P Q e e.target m ∨ ∀ b, Sector P Q e (semi R b) m)

def ChartComparison (P : SheetMap X a true J) (Q : SheetMap Y u false J)
    (F : C(ℍ,Z)) (z : ℍ) : Prop :=
  ∃ (e : OpenPartialHomeomorph Z ℂ) (R : ℝ) (m : ℕ) (T : ℂ →L[ℝ] ℂ) (v ρ : ℝ),
    F z ∈ e.source ∧ e.target = ball 0 R ∧ R ≤ 1 ∧ Layout P Q e R m ∧
    HasStrictFDerivAt (developed F e) T (z:ℂ) ∧ 0 ≤ v ∧ density m (e (F z)) ≤ ρ ∧
    ∀ w : ℂ, Real.exp v * ρ * ‖T w‖ = z.im⁻¹ * ‖w‖

private theorem density_regular (m : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousAt (density m) w ∧ 0 ≤ density m w := by
  by_cases h : m = 1
  · have hp := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hw (by decide : (2 : ℕ) ≠ 0))
    have hd : density m = diskDensity := by ext; simp [Conformal.density,h]
    rw [hd]
    exact ⟨continuousAt_const.div (continuousAt_const.sub (continuousAt_id.norm.pow 2)) hp.ne',
      div_nonneg (by norm_num) hp.le⟩
  have hp := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hw (by decide : (4 : ℕ) ≠ 0))
  have hd : density m = coneDensity := by ext; simp [Conformal.density,h]
  rw [hd]
  exact ⟨(continuousAt_const.mul continuousAt_id.norm).div
    (continuousAt_const.sub (continuousAt_id.norm.pow 4)) hp.ne',
    div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hp.le⟩

theorem comparison_budget {P : SheetMap X a true J} {Q : SheetMap Y u false J}
    {F : C(ℍ,Z)} (h : ∀ z, ChartComparison P Q F z) : LocalBudget (rawSteps P Q) F := by
  intro ε he z
  obtain ⟨e,R,m,T,v,ρ,hz,ht,hr,dev,hT,hv,hρ,iso⟩ := h z
  have hc : Convex ℝ e.target := by rw [ht]; exact convex_ball _ _
  have hu : ‖e (F z)‖ < 1 := by
    have hh := e.map_source hz
    rw [ht,mem_ball,dist_zero_right] at hh
    exact hh.trans_le hr
  obtain ⟨cont,nn⟩ := density_regular m hu
  have bound : DensityChords (rawSteps P Q) e (density m) := by
    rcases dev with ⟨rfl|rfl,dev⟩
    · exact regular_chart ht hr dev
    · exact tip_chart ht hr dev
  exact local_chord_budget hz hc bound cont nn hT (domination_to_slope z T hv nn hρ iso) he

variable (hL : 0 < L) (sa : Spaced (translates X a) L) (su : Spaced (translates Y u) L)

def Comparison (F : C(ℍ,JoinedSpace hL sa su)) :=
  ∀ z, ChartComparison (leftMap hL sa su) (rightMap hL sa su) F z

theorem joined_budget {F : C(ℍ,JoinedSpace hL sa su)}
    (h : Comparison hL sa su F) : LocalBudget (joinedSteps hL sa su) F :=
  comparison_budget h

theorem dist_of_comparison (hx : L ≤ sys X) (hy : L ≤ sys Y)
    (matchup : Matched X Y L (fun i => path (a i)) (fun i => path (u i)))
    {F : C(ℍ,JoinedSpace hL sa su)} (cov : IsCoveringMap F) (h : Comparison hL sa su F)
    {x y : ℍ} (he : F x = F y) (hne : x ≠ y) : L ≤ dist x y :=
  dist_of_local_budget cov (joined_budget hL sa su h)
    (joined_contracts hL sa su hx hy matchup) he hne

end EveryGenus37.Slit

