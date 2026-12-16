import EveryGenus37.Seam
import EveryGenus37.SlitAsymptotic
import EveryGenus37.SlitFlow
import Transfer.AreaStep

/-! Product placement in the exact marked upper-half-plane model. -/

open Density MeasureTheory SystolicGrowth Set Filter
open scoped UpperHalfPlane

noncomputable section
namespace EveryGenus37.Slit

def base {p : ℕ} (X : Surface p) : UnmarkedQuotient p :=
  ⟨X.Γ, X.discrete, X.free, X.compact⟩

theorem surface_law (flow : FrameLaw) {g p : ℕ} (hg : 0 < g) (hp : 2 ≤ p)
    (hgp : g ≤ 4 * (p - 1)) (X : Surface p) (L : ℝ) :
    ∃ μ : Measure Frames, IsProbabilityMeasure μ ∧
      BallLaw μ L (projected (base X)) (128 / g) := by
  obtain ⟨F, hf, hF⟩ := Transfer.area_of_marked Transfer.sewn_area hp X
  have hgp' : (g : ℝ) ≤ 4 * ((p : ℝ) - 1) := by
    have h' : (g : ℝ) + 4 ≤ 4 * p := by exact_mod_cast (show g + 4 ≤ 4 * p by omega)
    linarith
  refine quotient_law flow (base X) (F := F) hf (by exact_mod_cast hg) ?_ L
  rw [measureReal_def, hF]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [Real.pi_gt_three]

theorem placement_of_frame_law (flow : FrameLaw) : ∀ᶠ g in atTop, PlacementAt g := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_budget (C := 128) (by norm_num))] with g hg h
  intro p q r hp hq hgp hgq hr X Y _ _
  obtain ⟨μ, hμ, ha⟩ := surface_law flow hg hp hgp X (lengthGoal g)
  obtain ⟨ν, hν, hb⟩ := surface_law flow hg hq hgq Y (lengthGoal g)
  obtain ⟨f, hf⟩ := placement_from_balls h.2.1 (by positivity) (by positivity)
    (projected_short (base X) _) (projected_short (base Y) _) ha hb r (h.2.2 r hr.le)
  refine ⟨fun i => path (f i).1, fun i => path (f i).2,
    fun i s _ t _ => path_isometry (f i).1 s t,
    fun i s _ t _ => path_isometry (f i).2 s t, ?_⟩
  intro i j hij s hs t ht γ δ
  obtain ⟨h₁, h₂, h₃⟩ := hf hij s hs t ht
  have hγ := (base X).liftOrbitDist_le (path (f i).1 s) (path (f j).1 t) γ
  have hδ := (base Y).liftOrbitDist_le (path (f i).2 s) (path (f j).2 t) δ
  exact ⟨h₁.trans_le hγ, h₂.trans_le hδ, h₃.trans_le (add_le_add hγ hδ)⟩

end EveryGenus37.Slit

