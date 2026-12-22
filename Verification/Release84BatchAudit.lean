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
    a := a.insert `ANNS.ChapterIII.PerezContactAlgebra
    a := a.insert `ANNS.ChapterIII.PerezContactCollar
    a := a.insert `ANNS.ChapterIII.PerezContactData
    a := a.insert `ANNS.ChapterIII.PerezContactInterior
    a := a.insert `ANNS.ChapterIII.PerezContactInverse
    a := a.insert `ANNSUedaBridge.AmbientDiskBounds
    a := a.insert `ANNSUedaBridge.LinearGermScale
    a := a.insert `ANNSUedaBridge.PerezLimitChart
    a := a.insert `ANNSUedaBridge.PerezCommonBranch
    a := a.insert `ANNSUedaBridge.PerezReflected
    a := a.insert `ANNSUedaBridge.PerezInnerChange
    a := a.insert `ANNSUedaBridge.PerezSubdiscs
    a := a.insert `ANNS.ChapterIII.PerezContactCap
    a := a.insert `ANNS.ChapterIII.PerezContactUniform
    a := a.insert `ANNSUedaBridge.AmbientDiskCauchy
    a := a.insert `ANNSUedaBridge.LinearGermNormalize
    a := a.insert `ANNSUedaBridge.PerezExternalTrace
    a := a.insert `ANNSUedaBridge.PerezInnerRim
    a := a.insert `ANNSUedaBridge.PerezSubdiscsChart
    a := a.insert `ANNS.ChapterIII.PerezContactContinuity
    a := a.insert `ANNSUedaBridge.AmbientDiskChart
    a := a.insert `ANNSUedaBridge.PerezCommonAnnulus
    a := a.insert `ANNSUedaBridge.PerezInnerBoundary
    a := a.insert `ANNSUedaBridge.PerezSubdiscsExterior
    a := a.insert `ANNS.ChapterIII.PerezContactContraction
    a := a.insert `ANNSUedaBridge.AmbientDiskEquation
    a := a.insert `ANNSUedaBridge.PerezCommonContinuity
    a := a.insert `ANNSUedaBridge.PerezInner
    a := a.insert `ANNS.ChapterIII.PerezContactSimplyConnected
    a := a.insert `ANNSUedaBridge.AmbientDiskCoherence
    a := a.insert `ANNSUedaBridge.PerezAngleLimit
    a := a.insert `ANNSUedaBridge.PerezInnerSubdisc
    a := a.insert `ANNS.ChapterIII.PerezContactNest
    a := a.insert `ANNSUedaBridge.AmbientDiskAdmissible
    a := a.insert `ANNSUedaBridge.PerezComparison265
    a := a.insert `ANNS.ChapterIII.PerezContactTransport
    a := a.insert `ANNSUedaBridge.AmbientDiskSupremum
    a := a.insert `ANNS.ChapterIII.PerezContactDomain
    a := a.insert `ANNSUedaBridge.AmbientDiskUnivalent
    a := a.insert `ANNSUedaBridge.AmbientDiskImage
    a := a.insert `ANNSUedaBridge.AmbientDiskAutomorphism
    a := a.insert `ANNSUedaBridge.AmbientDiskLargest
    a := a.insert `ANNSUedaBridge.AmbientDiskOrder
    a := a.insert `ANNSUedaBridge.AmbientScaleRadius
    a := a.insert `ANNSUedaBridge.AmbientScaleChart
    a := a.insert `ANNSUedaBridge.AmbientScaleOrder
    a := a.insert `ANNSUedaBridge.SiegelEnclosingSchwarz
    a := a.insert `ANNSUedaBridge.SiegelEnclosingMultiplier
    a := a.insert `ANNSUedaBridge.SiegelEnclosingRotation
    a := a.insert `ANNSUedaBridge.SiegelEnclosingRiemann
    a := a.insert `ANNS.ChapterIII.PerezContactRadius
    a := a.insert `ANNS.ChapterIII.PerezContactClosure
    a := a.insert `ANNS.ChapterIII.PerezContactMaximality
    a := a.insert `ANNS.ChapterIII.PerezQuadraticDisc
    a := a.insert `ANNS.ChapterIII.PerezContactLimit
    a := a.insert `ANNSUedaBridge.PerezBoundaryContact
    a := a.insert `ANNSUedaBridge.PerezInvariantCompactum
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
  logInfo m!"RELEASE84_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DeltaAudit
