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
    a := a.insert `ANNS.ChapterIII.CurveSectionInclusion
    a := a.insert `ANNS.ChapterIII.CurveMarkedPeriods
    a := a.insert `ANNSUedaBridge.CremerFormalSeries
    a := a.insert `ANNSUedaBridge.CremerOpenSets
    a := a.insert `ANNSUedaBridge.HermanMotionTail
    a := a.insert `ANNS.ChapterIII.CurveEffectiveGrowth
    a := a.insert `ANNS.ChapterIII.CurveUniformizedModel
    a := a.insert `ANNSUedaBridge.CremerFormalRadius
    a := a.insert `ANNSUedaBridge.CremerParameterSet
    a := a.insert `ANNSUedaBridge.HermanMotionBand
    a := a.insert `ANNS.ChapterIII.CurveEllipticSections
    a := a.insert `ANNS.ChapterIII.CurveUniformizedTypes
    a := a.insert `ANNSUedaBridge.CremerFormalInverse
    a := a.insert `ANNSUedaBridge.CremerNull
    a := a.insert `ANNSUedaBridge.HermanMotionLoss
    a := a.insert `ANNS.ChapterIII.CurveEllipticFrame
    a := a.insert `ANNS.ChapterIII.CurveUniformizedLines
    a := a.insert `ANNSUedaBridge.CremerFormalChart
    a := a.insert `ANNSUedaBridge.CremerMeasure
    a := a.insert `ANNSUedaBridge.HermanMotionUniform
    a := a.insert `ANNS.ChapterIII.CurveSphereSections
    a := a.insert `ANNS.ChapterIII.CurveUniformizedNumbers
    a := a.insert `ANNSUedaBridge.CremerFormalZero
    a := a.insert `ANNSUedaBridge.HermanMotionStep
    a := a.insert `ANNS.ChapterIII.CurveSphereJets
    a := a.insert `ANNS.ChapterIII.CurveUniformizedMetric
    a := a.insert `ANNSUedaBridge.CremerFormalData
    a := a.insert `ANNSUedaBridge.HermanMotionBuffer
    a := a.insert `ANNS.ChapterIII.CurveSphereLinearSystem
    a := a.insert `ANNS.ChapterIII.CurveTypeReference
    a := a.insert `ANNSUedaBridge.CremerFormalTerms
    a := a.insert `ANNSUedaBridge.HermanMotionSpace
    a := a.insert `ANNS.ChapterIII.CurveSmallGenusCovers
    a := a.insert `ANNS.ChapterIII.CurveUniformizedRoots
    a := a.insert `ANNSUedaBridge.CremerFormalDirection
    a := a.insert `ANNSUedaBridge.HermanMotionGap
    a := a.insert `ANNS.ChapterIII.CurveGenusObstruction
    a := a.insert `ANNS.ChapterIII.CurveModelKodaira
    a := a.insert `ANNSUedaBridge.CremerFormalReverse
    a := a.insert `ANNSUedaBridge.HermanMotionPeriod
    a := a.insert `ANNS.ChapterIII.CurveUniformizationCriterion
    a := a.insert `ANNS.ChapterIII.CurveModelProjectivity
    a := a.insert `ANNSUedaBridge.CremerFormalScaling
    a := a.insert `ANNSUedaBridge.HermanMotionOverlap
    a := a.insert `ANNSUedaBridge.CremerFormalDisc
    a := a.insert `ANNSUedaBridge.HermanMotionReduction
    a := a.insert `ANNSUedaBridge.CremerFormalConclusion
    a := a.insert `ANNSUedaBridge.HermanBranchDomains
    a := a.insert `ANNSUedaBridge.HermanBranchBuffers
    a := a.insert `ANNSUedaBridge.HermanBranchStraight
    a := a.insert `ANNSUedaBridge.HermanBranchEdge
    a := a.insert `ANNSUedaBridge.HermanBranchCrossing
    a := a.insert `ANNSUedaBridge.HermanBranchUnique
    a := a.insert `ANNSUedaBridge.HermanBranchShared
    a := a.insert `ANNSUedaBridge.HermanBranchPeriod
    a := a.insert `ANNSUedaBridge.HermanBranchAdvance
    a := a.insert `ANNSUedaBridge.HermanBranchShift
    a := a.insert `ANNSUedaBridge.HermanBranchRepresentatives
    a := a.insert `ANNSUedaBridge.HermanBranchDescent
    a := a.insert `ANNSUedaBridge.HermanBranchAnalytic
    a := a.insert `ANNSUedaBridge.HermanBranchCover
    a := a.insert `ANNSUedaBridge.HermanBranchMissing
    a := a.insert `ANNSUedaBridge.HermanScaleParameters
    a := a.insert `ANNSUedaBridge.HermanScaleProduct
    a := a.insert `ANNSUedaBridge.HermanScaleDenominator
    a := a.insert `ANNSUedaBridge.HermanScaleTransport
    a := a.insert `ANNSUedaBridge.HermanScaleCover
    a := a.insert `ANNSUedaBridge.HermanScaleExponential
    a := a.insert `ANNSUedaBridge.HermanScaleAnnulus
    a := a.insert `ANNSUedaBridge.HermanScaleMobius
    a := a.insert `ANNSUedaBridge.HermanScaleValid
    a := a.insert `ANNSUedaBridge.HermanScaleRotation
    a := a.insert `ANNSUedaBridge.HermanScalePerturbation
    a := a.insert `ANNSUedaBridge.HermanScaleMultiplier
    a := a.insert `ANNSUedaBridge.HermanFractionTerms
    a := a.insert `ANNSUedaBridge.HermanFractionNear
    a := a.insert `ANNSUedaBridge.HermanFractionRegular
    a := a.insert `ANNSUedaBridge.HermanFractionDefect
    a := a.insert `ANNSUedaBridge.HermanFractionBound
    a := a.insert `ANNSUedaBridge.HermanFractionContinuous
    a := a.insert `ANNSUedaBridge.HermanFractionRemoval
    a := a.insert `ANNSUedaBridge.HermanFractionFormula
    a := a.insert `ANNSUedaBridge.HermanFractionImage
    a := a.insert `ANNSUedaBridge.HermanFractionStep
    a := a.insert `ANNSUedaBridge.HermanFractionUnit
    a := a.insert `ANNSUedaBridge.HermanFractionLog
    a := a.insert `ANNSUedaBridge.HermanFractionLift
    a := a.insert `ANNSUedaBridge.HermanFractionTurn
    a := a.insert `ANNSUedaBridge.HermanFractionFixed
    a := a.insert `ANNSUedaBridge.HermanFractionUnivalent
    a := a.insert `ANNSUedaBridge.HermanAngleFactors
    a := a.insert `ANNSUedaBridge.HermanAngleVariation
    a := a.insert `ANNSUedaBridge.HermanAngleTurn
    a := a.insert `ANNSUedaBridge.HermanAngleReal
    a := a.insert `ANNSUedaBridge.HermanAngleDerivative
    a := a.insert `ANNSUedaBridge.HermanAngleControl
    a := a.insert `ANNSUedaBridge.HermanAnglePositive
    a := a.insert `ANNSUedaBridge.HermanAngleRelative
    a := a.insert `ANNSUedaBridge.HermanAngleHeight
    a := a.insert `ANNSUedaBridge.HermanAngleCentral
    a := a.insert `ANNSUedaBridge.HermanAngleStep
    a := a.insert `ANNSUedaBridge.HermanAngleUpdate
    a := a.insert `ANNSUedaBridge.HermanPhysicalWindow
    a := a.insert `ANNSUedaBridge.HermanPhysicalBuffer
    a := a.insert `ANNSUedaBridge.HermanPhysicalVertical
    a := a.insert `ANNSUedaBridge.HermanPhysicalHeight
    a := a.insert `ANNSUedaBridge.HermanPhysicalStraight
    a := a.insert `ANNSUedaBridge.HermanPhysicalDomain
    a := a.insert `ANNSUedaBridge.HermanPhysicalSeam
    a := a.insert `ANNSUedaBridge.HermanPhysicalCrossing
    a := a.insert `ANNSUedaBridge.HermanPhysicalTurn
    a := a.insert `ANNSUedaBridge.HermanPhysicalOrbit
    a := a.insert `ANNSUedaBridge.HermanAxisInterval
    a := a.insert `ANNSUedaBridge.HermanAxisEndpoints
    a := a.insert `ANNSUedaBridge.HermanAxisAngles
    a := a.insert `ANNSUedaBridge.HermanAxisChange
    a := a.insert `ANNSUedaBridge.HermanAxisRecovery
    a := a.insert `ANNSUedaBridge.HermanAxisWindow
    a := a.insert `ANNSUedaBridge.HermanAxisOverlap
    a := a.insert `ANNSUedaBridge.HermanAxisAnalytic
    a := a.insert `ANNSUedaBridge.HermanAxisExtension
    a := a.insert `ANNSUedaBridge.HermanAxisBounded
    a := a.insert `ANNSUedaBridge.HermanAxisConstruction
    a := a.insert `ANNSUedaBridge.HermanOptimalLocal
    a := a.insert `ANNSUedaBridge.HermanOptimalExamples
    a := a.insert `ANNSUedaBridge.HermanOptimalGlobal
    a := a.insert `ANNSUedaBridge.HermanOptimalComparison
    a := a.insert `ANNSUedaBridge.HermanOptimalSeparation
    a := a.insert `ANNSUedaBridge.HermanOptimalRational
    a := a.insert `ANNSUedaBridge.HermanOptimal
    a := a.insert `ANNSUedaBridge.CremerDivergence
    a := a.insert `ANNSUedaBridge.WeldingLiftCoordinate
    a := a.insert `ANNSUedaBridge.CremerPower
    a := a.insert `ANNSUedaBridge.WeldingLiftRegular
    a := a.insert `ANNSUedaBridge.CremerLogBound
    a := a.insert `ANNSUedaBridge.WeldingLiftSpeed
    a := a.insert `ANNSUedaBridge.CremerLogSqueeze
    a := a.insert `ANNSUedaBridge.WeldingLiftPositive
    a := a.insert `ANNSUedaBridge.CremerRootLimit
    a := a.insert `ANNSUedaBridge.WeldingLiftOrientation
    a := a.insert `ANNSUedaBridge.CremerGrowth
    a := a.insert `ANNSUedaBridge.WeldingLiftSmooth
    a := a.insert `ANNSUedaBridge.WeldingLiftRotation
    a := a.insert `ANNSUedaBridge.WeldingLiftObstruction
    a := a.insert `ANNSUedaBridge.WeldingLiftQuadratic
    a := a.insert `ANNSUedaBridge.WeldingLiftMatch
    a := a.insert `ANNSUedaBridge.WeldingLiftExample
    a := a.insert `ANNSUedaBridge.WeldingLiftConsequences
    a := a.insert `ANNSUedaBridge.WeldingLiftConclusion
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
  logInfo m!"RELEASE83_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DeltaAudit
