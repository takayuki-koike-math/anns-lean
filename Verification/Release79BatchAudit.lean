import ANNS
import Lean

set_option maxRecDepth 4096

/- Independent audit of the statements and proof terms for the additional entry points. -/
namespace DeltaAudit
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
  let env ← getEnv
  let kernel := env.toKernelEnv
  let banned : Array Name := #[
    `ANNS.ChapterIII.Dynamics.Quadratic.FiniteEstimate,
    `ANNS.ChapterIII.IntersectionCup.Triangulable,
    `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  for n in banned do
    if (kernel.find? n).isNone then throwError m!"missing negative control {n}"
  let names : Std.HashSet Name := Id.run do
    let mut a : Std.HashSet Name := {}
    a := a.insert `ANNS.ChapterIII.PerezShear
    a := a.insert `ANNS.ChapterIII.PerezAreaLimit
    a := a.insert `ANNS.ChapterIII.PerezOuter
    a := a.insert `ANNS.ChapterIII.PerezEllipse
    a := a.insert `ANNS.ChapterIII.PerezEnclosure
    a := a.insert `ANNS.ChapterIII.PerezBesselBase
    a := a.insert `ANNS.ChapterIII.PerezBesselModes
    a := a.insert `ANNS.ChapterIII.PerezBessel
    a := a.insert `ANNS.ChapterIII.PerezPolarBase
    a := a.insert `ANNS.ChapterIII.PerezPolarIntegral
    a := a.insert `ANNS.ChapterIII.PerezPolar
    a := a.insert `ANNS.ChapterIII.PerezOddBase
    a := a.insert `ANNS.ChapterIII.PerezOddBounds
    a := a.insert `ANNS.ChapterIII.PerezOddLaurent
    a := a.insert `ANNS.ChapterIII.PerezOddSeries
    a := a.insert `ANNS.ChapterIII.PerezOddTail
    a := a.insert `ANNS.ChapterIII.PerezAreaTheorem
    a := a.insert `ANNSUedaBridge.CylinderEnvelope
    a := a.insert `ANNSUedaBridge.CylinderPrimitive
    a := a.insert `ANNSUedaBridge.CylinderBounds
    a := a.insert `ANNSUedaBridge.CylinderSolution
    a := a.insert `ANNSUedaBridge.CylinderDecay
    a := a.insert `ANNSUedaBridge.CylinderLimits
    a := a.insert `ANNSUedaBridge.CylinderWirtinger
    a := a.insert `ANNSUedaBridge.CylinderWaves
    a := a.insert `ANNSUedaBridge.CylinderMode
    a := a.insert `ANNSUedaBridge.CylinderTop
    a := a.insert `ANNSUedaBridge.CylinderExpansion
    a := a.insert `ANNSUedaBridge.CylinderAlgebra
    a := a.insert `ANNSUedaBridge.CylinderAdditive
    a := a.insert `ANNSUedaBridge.CylinderResponse
    a := a.insert `ANNSUedaBridge.CylinderInverse
    a := a.insert `ANNSUedaBridge.CylinderSeries
    a := a.insert `ANNSUedaBridge.CylinderSystem
    a := a.insert `ANNSUedaBridge.CylinderJacobian
    a := a.insert `ANNSUedaBridge.CylinderCoordinates
    a := a.insert `ANNSUedaBridge.CylinderStraightening
    a := a.insert `ANNSUedaBridge.CylinderMajorant
    a := a.insert `ANNSUedaBridge.CylinderCoefficientBound
    a := a.insert `ANNSUedaBridge.CylinderWindow
    a := a.insert `ANNSUedaBridge.CylinderSample
    a := a.insert `ANNSUedaBridge.CylinderFourier
    a := a.insert `ANNSUedaBridge.CylinderPeriodization
    a := a.insert `ANNSUedaBridge.CylinderProfile
    a := a.insert `ANNSUedaBridge.CylinderHorizontal
    a := a.insert `ANNSUedaBridge.CylinderKernel
    return a
  let actual := env.header.moduleNames.filter (fun m => names.contains m)
  unless actual.size == names.size do throwError m!"Some modules missing {actual.size} / {names.size}"
  let goals : Array Name := env.constants.fold (init := #[]) fun acc k _ =>
    match env.getModuleIdxFor? k with
    | none => acc
    | some i => if names.contains env.header.moduleNames[i.toNat]! then acc.push k else acc
  if goals.isEmpty then throwError "empty list"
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
  logInfo m!"RELEASE79_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DeltaAudit
