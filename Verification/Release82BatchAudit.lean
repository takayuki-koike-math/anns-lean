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
    a := a.insert `ANNS.ChapterIII.CurveTranslationDifferential
    a := a.insert `ANNS.ChapterIII.TangentWinding
    a := a.insert `ANNS.ChapterIII.CurveRadialOrder
    a := a.insert `ANNSUedaBridge.HermanVisitGap
    a := a.insert `ANNSUedaBridge.HermanEdgeTranslate
    a := a.insert `ANNS.ChapterIII.CurveTranslationFrame
    a := a.insert `ANNS.ChapterIII.TangentIndexLift
    a := a.insert `ANNS.ChapterIII.CurvePointParameter
    a := a.insert `ANNSUedaBridge.HermanVisitScan
    a := a.insert `ANNSUedaBridge.HermanEdgeResponse
    a := a.insert `ANNS.ChapterIII.EllipticUniformizer
    a := a.insert `ANNS.ChapterIII.TangentIndexCircle
    a := a.insert `ANNS.ChapterIII.CurveStalkOrder
    a := a.insert `ANNSUedaBridge.HermanVisitTail
    a := a.insert `ANNSUedaBridge.HermanEdgeSum
    a := a.insert `ANNS.ChapterIII.EllipticDifferential
    a := a.insert `ANNS.ChapterIII.TangentIndexFactor
    a := a.insert `ANNS.ChapterIII.CurvePointExponent
    a := a.insert `ANNSUedaBridge.HermanVisitSum
    a := a.insert `ANNSUedaBridge.HermanEdgeInverse
    a := a.insert `ANNS.ChapterIII.EllipticDegreeZero
    a := a.insert `ANNS.ChapterIII.TangentMetricOrder
    a := a.insert `ANNS.ChapterIII.CurveSectionMultiplicity
    a := a.insert `ANNSUedaBridge.HermanVisitBound
    a := a.insert `ANNSUedaBridge.HermanEdgeIteration
    a := a.insert `ANNS.ChapterIII.EllipticBiholoFrame
    a := a.insert `ANNS.ChapterIII.CurveSectionDegree
    a := a.insert `ANNSUedaBridge.HermanVisitEventually
    a := a.insert `ANNSUedaBridge.HermanEdgeSystem
    a := a.insert `ANNS.ChapterIII.EllipticTypeDegree
    a := a.insert `ANNS.ChapterIII.TangentCoordinateVector
    a := a.insert `ANNS.ChapterIII.CurveSectionZeros
    a := a.insert `ANNSUedaBridge.HermanVisitCatch
    a := a.insert `ANNSUedaBridge.HermanEdgeCorrection
    a := a.insert `ANNS.ChapterIII.TangentCoordinateFrame
    a := a.insert `ANNS.ChapterIII.CurveCoordinateSum
    a := a.insert `ANNSUedaBridge.HermanVisitCompare
    a := a.insert `ANNSUedaBridge.HermanEdgeBounds
    a := a.insert `ANNS.ChapterIII.SphereCoordinateChange
    a := a.insert `ANNSUedaBridge.HermanVisitCharacterization
    a := a.insert `ANNSUedaBridge.HermanEdgeCauchy
    a := a.insert `ANNS.ChapterIII.SphereVectorField
    a := a.insert `ANNSUedaBridge.HermanVisitSize
    a := a.insert `ANNSUedaBridge.HermanEdgeSlice
    a := a.insert `ANNS.ChapterIII.SphereVectorZero
    a := a.insert `ANNSUedaBridge.HermanVisitLow
    a := a.insert `ANNSUedaBridge.HermanEdgeCut
    a := a.insert `ANNS.ChapterIII.SphereVectorOrder
    a := a.insert `ANNSUedaBridge.HermanVisitMinimum
    a := a.insert `ANNSUedaBridge.HermanEdgeSupport
    a := a.insert `ANNS.ChapterIII.SphereVectorEquations
    a := a.insert `ANNSUedaBridge.HermanVisitRoom
    a := a.insert `ANNSUedaBridge.HermanEdgeWeighted
    a := a.insert `ANNS.ChapterIII.SphereParameterGerm
    a := a.insert `ANNSUedaBridge.HermanVisitSchedule
    a := a.insert `ANNSUedaBridge.HermanEdgePatch
    a := a.insert `ANNS.ChapterIII.SpherePointDivisor
    a := a.insert `ANNSUedaBridge.HermanVisitEnvelope
    a := a.insert `ANNSUedaBridge.HermanEdgeFunctions
    a := a.insert `ANNS.ChapterIII.SphereVectorDivisor
    a := a.insert `ANNSUedaBridge.HermanVisitShrink
    a := a.insert `ANNSUedaBridge.HermanEdgeCoefficients
    a := a.insert `ANNS.ChapterIII.SphereTangentClass
    a := a.insert `ANNSUedaBridge.HermanCycleOrbit
    a := a.insert `ANNSUedaBridge.HermanEdgeTolerance
    a := a.insert `ANNS.ChapterIII.SphereCanonicalDegree
    a := a.insert `ANNSUedaBridge.HermanCycleBase
    a := a.insert `ANNSUedaBridge.HermanWallTrace
    a := a.insert `ANNSUedaBridge.HermanCycleTransport
    a := a.insert `ANNSUedaBridge.HermanWallPiece
    a := a.insert `ANNSUedaBridge.HermanCycleObstruction
    a := a.insert `ANNSUedaBridge.HermanWallRatio
    a := a.insert `ANNSUedaBridge.HermanCycleBounded
    a := a.insert `ANNSUedaBridge.HermanWallJoin
    a := a.insert `ANNSUedaBridge.HermanCyclePeriod
    a := a.insert `ANNSUedaBridge.HermanWallEnds
    a := a.insert `ANNSUedaBridge.HermanCycleReverse
    a := a.insert `ANNSUedaBridge.HermanWallLocal
    a := a.insert `ANNSUedaBridge.HermanCycleFinite
    a := a.insert `ANNSUedaBridge.HermanWallRegion
    a := a.insert `ANNSUedaBridge.HermanCycleFamily
    a := a.insert `ANNSUedaBridge.HermanWallPullback
    a := a.insert `ANNSUedaBridge.HermanCycleMontel
    a := a.insert `ANNSUedaBridge.HermanWallMargin
    a := a.insert `ANNSUedaBridge.HermanCycleIterate
    a := a.insert `ANNSUedaBridge.HermanWallAnalytic
    a := a.insert `ANNSUedaBridge.HermanCycleClosed
    a := a.insert `ANNSUedaBridge.HermanWallWeld
    a := a.insert `ANNSUedaBridge.HermanCycleLimit
    a := a.insert `ANNSUedaBridge.HermanWallExistence
    a := a.insert `ANNSUedaBridge.HermanCycleRestriction
    a := a.insert `ANNSUedaBridge.HermanWallBuffer
    a := a.insert `ANNSUedaBridge.HermanCycleAngle
    a := a.insert `ANNSUedaBridge.HermanWallDerivative
    a := a.insert `ANNSUedaBridge.HermanCycleUnit
    a := a.insert `ANNSUedaBridge.HermanGermReflect
    a := a.insert `ANNSUedaBridge.HermanCycleUnivalent
    a := a.insert `ANNSUedaBridge.HermanGermScale
    a := a.insert `ANNSUedaBridge.HermanCycleConclusion
    a := a.insert `ANNSUedaBridge.HermanGermJet
    a := a.insert `ANNSUedaBridge.HermanCycleInteger
    a := a.insert `ANNSUedaBridge.HermanGermAxis
    a := a.insert `ANNSUedaBridge.HermanCycleLocal
    a := a.insert `ANNSUedaBridge.HermanGermSeam
    a := a.insert `ANNSUedaBridge.HermanGermSmall
    a := a.insert `ANNSUedaBridge.HermanGermPath
    a := a.insert `ANNSUedaBridge.HermanGermMargin
    a := a.insert `ANNSUedaBridge.HermanGermReturn
    a := a.insert `ANNSUedaBridge.HermanGermError
    a := a.insert `ANNSUedaBridge.HermanGermNormal
    a := a.insert `ANNSUedaBridge.HermanGermQuotient
    a := a.insert `ANNSUedaBridge.HermanGermFailure
    a := a.insert `ANNSUedaBridge.HermanGermGauss
    a := a.insert `ANNSUedaBridge.HermanGermSignal
    a := a.insert `ANNSUedaBridge.HermanGermAnalytic
    a := a.insert `ANNSUedaBridge.HermanGermCircle
    a := a.insert `ANNSUedaBridge.HermanTraceCollar
    a := a.insert `ANNSUedaBridge.HermanTraceTurn
    a := a.insert `ANNSUedaBridge.HermanTraceTransport
    a := a.insert `ANNSUedaBridge.HermanTraceTraps
    a := a.insert `ANNSUedaBridge.HermanTraceLift
    a := a.insert `ANNSUedaBridge.HermanTraceWitness
    a := a.insert `ANNSUedaBridge.HermanTraceSharp
    a := a.insert `ANNSUedaBridge.HermanTraceGlobal
    a := a.insert `ANNSUedaBridge.HermanTraceCriterion
    a := a.insert `ANNSUedaBridge.HermanTraceTails
    a := a.insert `ANNSUedaBridge.HermanLegPath
    a := a.insert `ANNSUedaBridge.HermanLegCoordinates
    a := a.insert `ANNSUedaBridge.HermanLegReturn
    a := a.insert `ANNSUedaBridge.HermanLegIterate
    a := a.insert `ANNSUedaBridge.HermanLegCycle
    a := a.insert `ANNSUedaBridge.HermanLegInteger
    a := a.insert `ANNSUedaBridge.HermanLegStrip
    a := a.insert `ANNSUedaBridge.HermanLegHorizontal
    a := a.insert `ANNSUedaBridge.HermanLegPartition
    a := a.insert `ANNSUedaBridge.HermanLegTransfer
    a := a.insert `ANNSUedaBridge.HermanLegGeometry
    a := a.insert `ANNS.ChapterIII.CotangentEvaluation
    a := a.insert `ANNS.ChapterIII.TangentMetricDual
    a := a.insert `ANNS.ChapterIII.TangentMetricFrame
    a := a.insert `ANNS.ChapterIII.TangentMetricSmooth
    a := a.insert `ANNS.ChapterIII.TangentMetricRealPart
    a := a.insert `ANNS.ChapterIII.TangentMetricCoordinate
    a := a.insert `ANNS.ChapterIII.TangentRealIndex
    a := a.insert `ANNS.ChapterIII.CanonicalRealZeros
    a := a.insert `ANNS.ChapterIII.CanonicalVectorSum
    a := a.insert `ANNS.ChapterIII.CanonicalVectorGenus
    a := a.insert `ANNS.ChapterIII.CanonicalIndexFormula
    a := a.insert `ANNS.ChapterIII.PerezDiskUniqueness
    a := a.insert `ANNS.ChapterIII.PerezExteriorUniqueness
    a := a.insert `ANNS.ChapterIII.PerezNormalizedLimit
    a := a.insert `ANNS.ChapterIII.PerezFullSequence
    a := a.insert `ANNS.ChapterIII.PerezInfinityBound
    a := a.insert `ANNS.ChapterIII.PerezInfinityConvergence
    a := a.insert `ANNS.ChapterIII.PerezNormalizedExterior
    a := a.insert `ANNSUedaBridge.HermanCircleCases
    a := a.insert `ANNS.ChapterIII.PerezCommonOuter
    a := a.insert `ANNS.ChapterIII.PerezMovingComposition
    a := a.insert `ANNS.ChapterIII.PerezCommonComposition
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
  logInfo m!"RELEASE82_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DeltaAudit
