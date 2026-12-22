import ANNS
import Lean

/- Independent audit of the statements and proof terms for (202) and (203). -/
namespace CupInputsAudit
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
    `ANNS.ChapterIII.IntersectionCup.Triangulable,
    `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RealTriangulation,
    `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  for n in banned do
    if (kernel.find? n).isNone then throwError m!"missing negative control {n}"
  let goals : Array Name := #[
    `ANNS.ChapterIII.IntersectionCup.formula_202_integral,
    `ANNS.ChapterIII.IntersectionCup.formula_203_integral,
    `ANNS.ChapterIII.IntersectionCup.cycle_exists,
    `ANNS.ChapterIII.IntersectionCup.integralDegree,
    `ANNS.ChapterIII.IntersectionCup.integralPairing,
    `ANNS.ChapterIII.IntersectionCup.integralPairing_ordinary,
    `ANNS.ChapterIII.IntersectionCup.integral_exists_unconditional,
    `ANNS.ChapterIII.IntersectionCup.integralPairing_surface,
    `ANNS.ChapterIII.IntersectionCup.integralPairing_curvature]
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
  logInfo m!"CUP_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end CupInputsAudit
