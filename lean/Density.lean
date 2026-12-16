import Density.FromTerminal
import Density.ArithmeticArea
import Density.Characters
import Density.Overlap
import Density.Poly.DirichletFanAngles
import Density.Relators
import Density.PolygonEuler
import Density.Poly.SurfaceBoundaryGraphWicksAssembly
import Density.Poly.OrientableWicksElementaryNormalization
import Density.GenusCharacters
import Density.UnramifiedRoot
import Density.Poly.TwoOpenCoverFundamentalGroup
import Density.AreaMarking
import Density.QuadraticNorms
import Density.SmallRoute
import Density.ClassProduct
import Density.NormPrinciple
import Density.UnitData
import Density.CountClasses
import Density.NormIndex
import Density.CompareEuler
import Density.TiltMajor
import Density.MassLip
import Density.Major

namespace Density

theorem density_of_central (h : Tower.CentralInput) : DensityTheorem :=
  density_of_tower (Tower.tower_of_central h)

theorem density_of_squareclasses (hs : Tower.UnramifiedSigns) (hb : Tower.TerminalSquares) :
    DensityTheorem :=
  density_of_central (Tower.central_of_arithmetic hs hb)

theorem density_of_norms (hn : Tower.QuadraticNorms) (hb : Tower.TerminalSquares) :
    DensityTheorem :=
  density_of_squareclasses (Tower.signs_of_norms hn) hb

theorem density_of_quadratic_norms (hn : Tower.QuadraticNorms) : DensityTheorem :=
  density_of_small_tower hn Tower.square_count

theorem density_of_norm_principle (hp : Tower.NormPrinciple) : DensityTheorem :=
  density_of_quadratic_norms (Tower.quadratic_norms_of_principle hp)

theorem density_of_index_bound (h : Norms.IndexBound) : DensityTheorem :=
  density_of_norm_principle (Norms.principle_of_index h)

theorem density_of_class_bound (h : Norms.ClassBound) : DensityTheorem :=
  density_of_index_bound (Norms.index_of_class_bound h)

theorem density_of_major (h : Norms.MajorInput) : DensityTheorem :=
  density_of_index_bound (Norms.index_of_major h)

theorem Norms.class_bound : Norms.ClassBound :=
  Norms.class_of_partial (Norms.partial_of_tilt (Norms.tilt_of_major Norms.Balance.major_input))

theorem Norms.index_bound : Norms.IndexBound :=
  Norms.index_of_class_bound Norms.class_bound

theorem Tower.norm_principle : Tower.NormPrinciple :=
  Norms.principle_of_index Norms.index_bound

theorem Tower.quadratic_norms : Tower.QuadraticNorms :=
  Tower.quadratic_norms_of_principle Tower.norm_principle

/-- The split Density theorem, with natural logarithm and an infinite set of integer genera. -/
theorem density : DensityTheorem :=
  density_of_quadratic_norms Tower.quadratic_norms

end Density
