import EveryGenus37.BanksOutput
import EveryGenus37.ConformalSew
import EveryGenus37.SpinAssembly
import EveryGenus37.SpinSewn
import EveryGenus37.SlitDirected

/-! The comparison, the smooth metric and the marking all use the same
quotient of the two cut surfaces. -/
open Set Density MeasureTheory
open scoped UpperHalfPlane
namespace EveryGenus37
open Slit Banks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 500000

theorem slit_sewing : SlitSewing := by
  intro p q r L hp hq hL X Y hx hy a b hab
  obtain ⟨f,g,hfg,sa,sb⟩ := frame_configuration hL hx hy hab
  let ha := disjoint_of_spaced hL sa
  let hb := disjoint_of_spaced hL sb
  let : ConnectedSpace (JoinedSpace hL sa sb) := sewn_connected hL ha hb
  let : T2Space (JoinedSpace hL sa sb) := sewn_t2 hL ha hb
  let : CompactSpace (JoinedSpace hL sa sb) := sewn_compact hL ha hb
  let : MeasurableSpace (JoinedSpace hL sa sb) := borel (JoinedSpace hL sa sb)
  let : BorelSpace (JoinedSpace hL sa sb) := ⟨rfl⟩
  obtain ⟨J,C,tips,ht,hcard,hdis,hr,hl,μ,hμ,hraw,ha'⟩ :=
    marked_charts hL sa sb hp hq hx hy
  have roots := hr.roots hx hy sa sb
  let _ := C.atlas.charted
  let _ := C.atlas.manifold
  exact C.sew hL hraw tips ht hdis hcard ha' hl (joined_contracts hL sa sb hx hy hfg)
    (fun _ _ h => lift_of_roots (C.background h) (roots.reindex C.atlas.index))

end EveryGenus37
