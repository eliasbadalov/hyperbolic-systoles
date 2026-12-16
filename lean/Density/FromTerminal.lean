import Density.FromBox
import Density.Terminal

namespace Density

theorem density_of_terminal_presentation (arith : Tower.TerminalPresentationInput)
    (quaternions : QuaternionInput) (topology : SurfaceAreaInput) : DensityTheorem :=
  density_from_tower_order_surface (Tower.real_tower arith) quaternions topology

end Density
