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
    a := a.insert `ANNSUedaBridge.FormalSpaceJets
    a := a.insert `ANNSUedaBridge.FormalSpaceInverse
    a := a.insert `ANNSUedaBridge.FormalSpaceUnits
    a := a.insert `ANNSUedaBridge.FormalSpaceLocalRing
    a := a.insert `ANNSUedaBridge.FormalSpaceInclusion
    a := a.insert `ANNSUedaBridge.FormalSpaceResidue
    a := a.insert `ANNSUedaBridge.FormalSpaceCriterion
    a := a.insert `ANNSUedaBridge.FormalSpaceNilpotent
    a := a.insert `ANNSUedaBridge.FormalSpaceFull
    a := a.insert `ANNSUedaBridge.FormalSpaceDefinition
    a := a.insert `ANNSUedaBridge.FormalSpaceJetMap
    a := a.insert `ANNSUedaBridge.FormalSpaceCategory
    a := a.insert `ANNSUedaBridge.FormalSpaceLimit
    a := a.insert `ANNSUedaBridge.FormalSpaceValues
    a := a.insert `ANNSUedaBridge.FormalSpaceEquality
    a := a.insert `ANNSUedaBridge.FormalSpaceFiniteGerm
    a := a.insert `ANNSUedaBridge.FormalSpaceProjection
    a := a.insert `ANNSUedaBridge.FormalSpaceStalkSquare
    a := a.insert `ANNSUedaBridge.FormalSpaceFiniteMap
    a := a.insert `ANNSUedaBridge.FormalSpaceClosedJets
    a := a.insert `ANNSUedaBridge.FormalSpaceFiniteOver
    a := a.insert `ANNSUedaBridge.FormalSpaceIntrinsic
    a := a.insert `ANNSUedaBridge.FormalSpaceCompatible
    a := a.insert `ANNSUedaBridge.FormalSpaceCocone
    a := a.insert `ANNSUedaBridge.FormalSpaceRadical
    a := a.insert `ANNSUedaBridge.FormalSpaceIntrinsicImage
    a := a.insert `ANNSUedaBridge.FormalSpaceCofinal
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
  logInfo m!"RELEASE86_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DeltaAudit
