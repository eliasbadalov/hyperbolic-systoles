import EveryGenus37.SlitFrames
import EveryGenus37.SlitMatched

/-! The C12 input for assembly, with fixed-time uniformity proved for
SL₂(ℝ) frames and every deck translate tested in the conclusion. -/

open Filter
namespace EveryGenus37.Slit

theorem placement_at : ∀ᶠ g in atTop, PlacementAt g :=
  placement_of_frame_law frame_law

#print axioms EveryGenus37.Slit.placement_at

end EveryGenus37.Slit

