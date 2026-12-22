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
    a := a.insert `ANNSUedaBridge.CylinderCut
    a := a.insert `ANNSUedaBridge.CylinderCutBounds
    a := a.insert `ANNSUedaBridge.CylinderSlice
    a := a.insert `ANNSUedaBridge.CylinderDerivative
    a := a.insert `ANNSUedaBridge.CylinderMask
    a := a.insert `ANNSUedaBridge.CylinderCoefficients
    a := a.insert `ANNSUedaBridge.CylinderRatio
    a := a.insert `ANNSUedaBridge.CylinderInterpolation
    a := a.insert `ANNSUedaBridge.CylinderCollar
    a := a.insert `ANNSUedaBridge.CylinderEnds
    a := a.insert `ANNSUedaBridge.CylinderWelding
    a := a.insert `ANNSUedaBridge.CollarBuffer
    a := a.insert `ANNSUedaBridge.CollarPreimage
    a := a.insert `ANNSUedaBridge.CollarInverse
    a := a.insert `ANNSUedaBridge.CollarSecond
    a := a.insert `ANNSUedaBridge.CollarBranches
    a := a.insert `ANNSUedaBridge.CollarBuffers
    a := a.insert `ANNSUedaBridge.CollarSecondLimit
    a := a.insert `ANNSUedaBridge.CollarSteps
    a := a.insert `ANNSUedaBridge.CollarSlide
    a := a.insert `ANNSUedaBridge.CollarPeriod
    a := a.insert `ANNSUedaBridge.CollarTranslation
    a := a.insert `ANNSUedaBridge.CollarExponential
    a := a.insert `ANNSUedaBridge.CollarStrip
    a := a.insert `ANNSUedaBridge.CollarFactor
    a := a.insert `ANNSUedaBridge.CollarExponentialBounds
    a := a.insert `ANNSUedaBridge.CollarScale
    a := a.insert `ANNSUedaBridge.CollarProjection
    a := a.insert `ANNSUedaBridge.CollarDistance
    a := a.insert `ANNSUedaBridge.CollarRepresentatives
    a := a.insert `ANNSUedaBridge.CollarDisplacement
    a := a.insert `ANNSUedaBridge.CollarPunctures
    a := a.insert `ANNSUedaBridge.CollarRemoval
    a := a.insert `ANNSUedaBridge.CollarFactorExtension
    a := a.insert `ANNSUedaBridge.CollarParent
    a := a.insert `ANNSUedaBridge.CollarParentClass
    a := a.insert `ANNSUedaBridge.CollarParentAction
    a := a.insert `ANNS.ChapterIII.PerezOddMontel
    a := a.insert `ANNS.ChapterIII.PerezOddAvoid
    a := a.insert `ANNS.ChapterIII.PerezExteriorLimit
    a := a.insert `ANNSUedaBridge.CollarSchwarz
    a := a.insert `ANNSUedaBridge.CollarLog
    a := a.insert `ANNSUedaBridge.CollarChild
    a := a.insert `ANNSUedaBridge.CollarQuotient
    a := a.insert `ANNSUedaBridge.CollarLift
    a := a.insert `ANNSUedaBridge.CollarChart
    a := a.insert `ANNSUedaBridge.CollarOtherFixed
    a := a.insert `ANNSUedaBridge.CollarRadius
    a := a.insert `ANNSUedaBridge.CollarAverages
    a := a.insert `ANNSUedaBridge.CollarMontel
    a := a.insert `ANNSUedaBridge.CollarInitial
    a := a.insert `ANNSUedaBridge.CollarConjugate
    a := a.insert `ANNSUedaBridge.CollarSign
    a := a.insert `ANNSUedaBridge.CollarHeight
    a := a.insert `ANNSUedaBridge.CollarThin
    a := a.insert `ANNSUedaBridge.CollarUpper
    a := a.insert `ANNSUedaBridge.CollarBridge
    a := a.insert `ANNSUedaBridge.CollarGauge
    a := a.insert `ANNSUedaBridge.CollarGaugeStep
    a := a.insert `ANNSUedaBridge.CollarSeam
    a := a.insert `ANNSUedaBridge.CollarLogReturn
    a := a.insert `ANNSUedaBridge.CollarGaugeLift
    a := a.insert `ANNSUedaBridge.CollarIntegralShift
    a := a.insert `ANNSUedaBridge.CollarOpening
    a := a.insert `ANNSUedaBridge.CollarOnDisk
    a := a.insert `ANNSUedaBridge.CollarCenter
    a := a.insert `ANNSUedaBridge.CollarRay
    a := a.insert `ANNSUedaBridge.CollarRestored
    a := a.insert `ANNSUedaBridge.CollarRenormalization
    a := a.insert `ANNSUedaBridge.CollarLogLoss
    a := a.insert `ANNSUedaBridge.CollarGauss
    a := a.insert `ANNSUedaBridge.GaussTails
    a := a.insert `ANNSUedaBridge.GaussDenominators
    a := a.insert `ANNSUedaBridge.GaussWeights
    a := a.insert `ANNSUedaBridge.GaussSum
    a := a.insert `ANNSUedaBridge.GaussSeries
    a := a.insert `ANNSUedaBridge.GaussBrjuno
    a := a.insert `ANNSUedaBridge.BrjunoYoccoz
    a := a.insert `ANNS.ChapterIII.PerezExteriorRecover
    a := a.insert `ANNS.ChapterIII.PerezInverseDisk
    a := a.insert `ANNS.ChapterIII.PerezExteriorOnto
    a := a.insert `ANNS.ChapterIII.PerezInverseUniform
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
  logInfo m!"RELEASE80_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DeltaAudit
