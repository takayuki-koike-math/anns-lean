import ANNS
import Lean

set_option maxRecDepth 4096

/- Independent audit of the statements and proof terms for the additional entry points. -/
namespace CellsAudit
open Lean Elab Command

private def dependencies (v : ConstantInfo) : Array Name :=
  let t := v.type.getUsedConstants
  match v with
  | .defnInfo a => t ++ a.value.getUsedConstants
  | .thmInfo a => t ++ a.value.getUsedConstants
  | .opaqueInfo a => t ++ a.value.getUsedConstants
  | .inductInfo a => t ++ a.ctors.toArray
  | .recInfo a => a.rules.foldl (fun deps rule => deps ++ rule.rhs.getUsedConstants) t
  | _ => t

set_option maxHeartbeats 0 in
run_cmd do
  let kernel := (← getEnv).toKernelEnv
  let banned : Array Name := #[
    `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RealTriangulation,
    `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  for n in banned do
    if (kernel.find? n).isNone then throwError m!"missing negative control {n}"
  let goals : Array Name := #[`ANNS.ChapterIII.IntersectionCup.triangulable_of_pure,
    `ANNS.ChapterIII.IntersectionCup.SmoothRetract.triangulable,
    `ANNS.ChapterIII.IntersectionCup.cells_for_cover,
    `ANNS.ChapterIII.IntersectionCup.pairing_ordinary_cells,
    `ANNS.ChapterIII.IntersectionCup.formula_202_cells,
    `ANNS.ChapterIII.IntersectionCup.formula_203_cells]
  let mut pending := goals
  let mut seen : Std.HashSet Name := {}
  for root in goals do seen := seen.insert root
  let mut i := 0
  while i < pending.size do
    let k := pending[i]!
    i := i + 1
    let some v := kernel.find? k | throwError m!"missing declaration {k}"
    if banned.contains k then throwError m!"banned dependency {k}"
    if let .axiomInfo _ := v then
      unless #[`propext,`Classical.choice,`Quot.sound].contains k do
        throwError m!"axiom {k}"
    for dep in dependencies v do
      unless seen.contains dep do
        pending := pending.push dep
        seen := seen.insert dep
  logInfo m!"CELLS_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end CellsAudit
