import Density.Assembly
import Density.Zeta

namespace Density

theorem zeta_input : ZetaInput := fun E _ _ _ => Zeta.zeta_bounds E

theorem density_of_three_inputs (tower : RealTowerInput) (box : IdealBoxInput)
    (arithmetic : ArithmeticInput) : DensityTheorem :=
  density_of_inputs tower box arithmetic zeta_input

end Density
