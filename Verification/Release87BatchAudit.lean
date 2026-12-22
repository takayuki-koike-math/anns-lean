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
    a := a.insert `ANNSUedaBridge.AffineBundle
    a := a.insert `ANNSUedaBridge.SchroederCorrection
    a := a.insert `ANNSUedaBridge.AffineGauge
    a := a.insert `ANNSUedaBridge.SchroederFixedJet
    a := a.insert `ANNSUedaBridge.AffineNorm
    a := a.insert `ANNSUedaBridge.SchroederJetPolynomial
    a := a.insert `ANNSUedaBridge.SchroederObstruction
    a := a.insert `ANNSUedaBridge.AffineCompact
    a := a.insert `ANNSUedaBridge.SchroederJetOrder
    a := a.insert `ANNSUedaBridge.AffineScale
    a := a.insert `ANNSUedaBridge.SchroederJetAnalytic
    a := a.insert `ANNSUedaBridge.AffineExhaustion
    a := a.insert `ANNSUedaBridge.SchroederJetLeading
    a := a.insert `ANNSUedaBridge.SchroederLifting
    a := a.insert `ANNSUedaBridge.AffineSection
    a := a.insert `ANNSUedaBridge.SchroederJetPost
    a := a.insert `ANNSUedaBridge.SchroederProposition
    a := a.insert `ANNSUedaBridge.AffinePatch
    a := a.insert `ANNSUedaBridge.SchroederJetDiscrepancy
    a := a.insert `ANNSUedaBridge.AffineGraphs
    a := a.insert `ANNSUedaBridge.SchroederJetKernel
    a := a.insert `ANNSUedaBridge.AffineWave
    a := a.insert `ANNSUedaBridge.SchroederJetCases
    a := a.insert `ANNSUedaBridge.AffineExterior
    a := a.insert `ANNSUedaBridge.SchroederJetCompatible
    a := a.insert `ANNSUedaBridge.AffineContact
    a := a.insert `ANNSUedaBridge.SchroederLiftingCriterion
    a := a.insert `ANNSUedaBridge.AffineBand
    a := a.insert `ANNSUedaBridge.AffineSublinear
    a := a.insert `ANNSUedaBridge.AffineConnected
    a := a.insert `ANNSUedaBridge.AffineRigidity
    a := a.insert `ANNSUedaBridge.AffineInfinity
    a := a.insert `ANNSUedaBridge.AffineOneEquation
    a := a.insert `ANNSUedaBridge.AffineStrictFiber
    a := a.insert `ANNSUedaBridge.AffineObstruction
    a := a.insert `ANNSUedaBridge.AffineQuadratic
    a := a.insert `ANNSUedaBridge.AffinePowers
    a := a.insert `ANNSUedaBridge.AffineLevi
    a := a.insert `ANNSUedaBridge.AffineWeight
    a := a.insert `ANNSUedaBridge.AffineProduct
    a := a.insert `ANNSUedaBridge.AffineCost
    a := a.insert `ANNSUedaBridge.AffineTest
    a := a.insert `ANNSUedaBridge.AffinePositive
    a := a.insert `ANNSUedaBridge.AffineConvex
    a := a.insert `ANNSUedaBridge.AffineLocal
    a := a.insert `ANNSUedaBridge.AffineCoordinates
    a := a.insert `ANNSUedaBridge.AffineFrame
    a := a.insert `ANNSUedaBridge.AffineRecovery
    a := a.insert `ANNSUedaBridge.AffineWindow
    a := a.insert `ANNSUedaBridge.AffineSigns
    a := a.insert `ANNSUedaBridge.AffinePhi
    a := a.insert `ANNSUedaBridge.AffineModel
    a := a.insert `ANNSUedaBridge.AffinePasting
    a := a.insert `ANNSUedaBridge.AffineSize
    a := a.insert `ANNSUedaBridge.AffineAverage
    a := a.insert `ANNSUedaBridge.AffineCurve
    a := a.insert `ANNSUedaBridge.AffineStein
    a := a.insert `ANNSUedaBridge.AffineChern
    a := a.insert `ANNSUedaBridge.AffineUnitary
    a := a.insert `ANNSUedaBridge.AffinePresentation
    a := a.insert `ANNSUedaBridge.AffineReframe
    a := a.insert `ANNSUedaBridge.AffineReduction
    a := a.insert `ANNSUedaBridge.AffineCompare
    a := a.insert `ANNSUedaBridge.AffineUniform
    a := a.insert `ANNSUedaBridge.AffineOrder
    a := a.insert `ANNSUedaBridge.AffineTheorem
    a := a.insert `ANNSUedaBridge.Koike410Chart
    a := a.insert `ANNSUedaBridge.Koike410Little
    a := a.insert `ANNSUedaBridge.Koike410Order
    a := a.insert `ANNSUedaBridge.Koike410Divisor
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
  logInfo m!"RELEASE87_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DeltaAudit
