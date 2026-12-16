import EveryGenus37.Conclusion
import Lean.Util.FoldConsts

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let mut todo := [`EveryGenus37.every_genus]
  let mut seen : NameSet := {}
  let mut axes : NameSet := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := kernel.find? c | throwError "Missing dependency {c}"
    if let .axiomInfo _ := ci then axes := axes.insert c
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do todo := d :: todo
  for n in [`Density.density, `Transfer.transfer] do
    if seen.contains n then throwError "Used an earlier final theorem {n}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in axes do
    unless allowed.contains n do throwError "Unexpected axiom {n}"
  for n in allowed do
    unless axes.contains n do throwError "Axiom readback mismatch {n}"
  logInfo m!"Proof graph traversal reached {seen.toList.length} constants. Standard axioms {axes.toList}. No dependency on Density.density or Transfer.transfer."
