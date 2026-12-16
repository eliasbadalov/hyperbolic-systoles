import Density.Join
import Density.IdealBox

namespace Density

theorem density_from_tower_order_surface (tower : RealTowerInput)
    (quaternions : QuaternionInput) (topology : SurfaceAreaInput) : DensityTheorem :=
  density_of_unsigned tower ideal_box quaternions topology

end Density
