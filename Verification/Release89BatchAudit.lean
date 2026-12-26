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
    a := a.insert `ANNSUedaBridge.CenterAdjunctionEquivalence
    a := a.insert `ANNSUedaBridge.CenterAdjunctionFactor
    a := a.insert `ANNSUedaBridge.CenterAdjunctionFunctors
    a := a.insert `ANNSUedaBridge.CenterAdjunctionNatural
    a := a.insert `ANNSUedaBridge.CenterAdjunctionProposition
    a := a.insert `ANNSUedaBridge.CenterAdjunctionWhole
    a := a.insert `ANNSUedaBridge.GradeChangeAmbient
    a := a.insert `ANNSUedaBridge.GradeChangeGerms
    a := a.insert `ANNSUedaBridge.GradeChangeInvariance
    a := a.insert `ANNSUedaBridge.GradeChangeShrink
    a := a.insert `ANNSUedaBridge.GradeChangeSpecified
    a := a.insert `ANNSUedaBridge.GradeChangeSquare
    a := a.insert `ANNSUedaBridge.IdealGradeCartier
    a := a.insert `ANNSUedaBridge.IdealGradeComparison
    a := a.insert `ANNSUedaBridge.IdealGradeCurve
    a := a.insert `ANNSUedaBridge.IdealGradeExact
    a := a.insert `ANNSUedaBridge.IdealGradeHypersurface
    a := a.insert `ANNSUedaBridge.IdealGradeInclusion
    a := a.insert `ANNSUedaBridge.IdealGradeNotation
    a := a.insert `ANNSUedaBridge.IdealGradePiece
    a := a.insert `ANNSUedaBridge.IdealGradeProjection
    a := a.insert `ANNSUedaBridge.IdealGradeScalars
    a := a.insert `ANNSUedaBridge.IdealGradeSection
    a := a.insert `ANNSUedaBridge.IdealGradeTensor
    a := a.insert `ANNSUedaBridge.JetCohomologyAcyclic
    a := a.insert `ANNSUedaBridge.JetCohomologyAmbient
    a := a.insert `ANNSUedaBridge.JetCohomologyCanonical
    a := a.insert `ANNSUedaBridge.JetCohomologyCenter
    a := a.insert `ANNSUedaBridge.JetCohomologyClosed
    a := a.insert `ANNSUedaBridge.JetCohomologyCover
    a := a.insert `ANNSUedaBridge.JetCohomologyDimension
    a := a.insert `ANNSUedaBridge.JetCohomologyEquation
    a := a.insert `ANNSUedaBridge.JetCohomologyLeray
    a := a.insert `ANNSUedaBridge.JetCohomologyLift
    a := a.insert `ANNSUedaBridge.JetCohomologyProposition
    a := a.insert `ANNSUedaBridge.JetCohomologyShift
    a := a.insert `ANNSUedaBridge.JetCohomologyStabilization
    a := a.insert `ANNSUedaBridge.JetCohomologyStein
    a := a.insert `ANNSUedaBridge.JetCohomologySupport
    a := a.insert `ANNSUedaBridge.JetCohomologyTransport
    a := a.insert `ANNSUedaBridge.JetComparisonComponents
    a := a.insert `ANNSUedaBridge.JetComparisonCone
    a := a.insert `ANNSUedaBridge.JetComparisonFamilies
    a := a.insert `ANNSUedaBridge.JetComparisonFunctorial
    a := a.insert `ANNSUedaBridge.JetComparisonLinear
    a := a.insert `ANNSUedaBridge.JetComparisonMaps
    a := a.insert `ANNSUedaBridge.JetComparisonModule
    a := a.insert `ANNSUedaBridge.JetComparisonNatural
    a := a.insert `ANNSUedaBridge.JetComparisonProjection
    a := a.insert `ANNSUedaBridge.JetComparisonQuotient
    a := a.insert `ANNSUedaBridge.JetComparisonTower
    a := a.insert `ANNSUedaBridge.JetFiniteFiniteness
    a := a.insert `ANNSUedaBridge.JetFiniteIntrinsic
    a := a.insert `ANNSUedaBridge.JetFiniteScalars
    a := a.insert `ANNSUedaBridge.JetKernelCompletion
    a := a.insert `ANNSUedaBridge.JetKernelDefinition
    a := a.insert `ANNSUedaBridge.JetKernelDetection
    a := a.insert `ANNSUedaBridge.JetKernelGerms
    a := a.insert `ANNSUedaBridge.JetKernelScalar
    a := a.insert `ANNSUedaBridge.JetKernelSource
    a := a.insert `ANNSUedaBridge.JetNeighborhoodAction
    a := a.insert `ANNSUedaBridge.JetNeighborhoodCofinal
    a := a.insert `ANNSUedaBridge.JetNeighborhoodCohomology
    a := a.insert `ANNSUedaBridge.JetNeighborhoodCommon
    a := a.insert `ANNSUedaBridge.JetNeighborhoodFormula
    a := a.insert `ANNSUedaBridge.JetNeighborhoodHomeo
    a := a.insert `ANNSUedaBridge.JetNeighborhoodNatural
    a := a.insert `ANNSUedaBridge.JetNeighborhoodOpen
    a := a.insert `ANNSUedaBridge.JetNeighborhoodProposition
    a := a.insert `ANNSUedaBridge.JetNeighborhoodRange
    a := a.insert `ANNSUedaBridge.JetNeighborhoodRefine
    a := a.insert `ANNSUedaBridge.JetNeighborhoodSequence
    a := a.insert `ANNSUedaBridge.JetRestrictionAugment
    a := a.insert `ANNSUedaBridge.JetRestrictionAway
    a := a.insert `ANNSUedaBridge.JetRestrictionClasses
    a := a.insert `ANNSUedaBridge.JetRestrictionContinuous
    a := a.insert `ANNSUedaBridge.JetRestrictionDescent
    a := a.insert `ANNSUedaBridge.JetRestrictionFamilies
    a := a.insert `ANNSUedaBridge.JetRestrictionFinal
    a := a.insert `ANNSUedaBridge.JetRestrictionInfinite
    a := a.insert `ANNSUedaBridge.JetRestrictionMorphisms
    a := a.insert `ANNSUedaBridge.JetRestrictionProposition
    a := a.insert `ANNSUedaBridge.JetRestrictionQuotient
    a := a.insert `ANNSUedaBridge.JetRestrictionSeparated
    a := a.insert `ANNSUedaBridge.JetRestrictionStage
    a := a.insert `ANNSUedaBridge.JetRestrictionTrace
    a := a.insert `ANNSUedaBridge.Koike410PAnalyticOverlap
    a := a.insert `ANNSUedaBridge.Koike410PApplication
    a := a.insert `ANNSUedaBridge.Koike410PBidisc
    a := a.insert `ANNSUedaBridge.Koike410PBothTheorems
    a := a.insert `ANNSUedaBridge.Koike410PChart
    a := a.insert `ANNSUedaBridge.Koike410PClosure
    a := a.insert `ANNSUedaBridge.Koike410PCoefficient
    a := a.insert `ANNSUedaBridge.Koike410PCompactified
    a := a.insert `ANNSUedaBridge.Koike410PComparison
    a := a.insert `ANNSUedaBridge.Koike410PContinuity
    a := a.insert `ANNSUedaBridge.Koike410PCover
    a := a.insert `ANNSUedaBridge.Koike410PCurveChart
    a := a.insert `ANNSUedaBridge.Koike410PDense
    a := a.insert `ANNSUedaBridge.Koike410PDescent
    a := a.insert `ANNSUedaBridge.Koike410PDiscrepancy
    a := a.insert `ANNSUedaBridge.Koike410PEquivalence
    a := a.insert `ANNSUedaBridge.Koike410PEscape
    a := a.insert `ANNSUedaBridge.Koike410PFinite
    a := a.insert `ANNSUedaBridge.Koike410PFiniteType
    a := a.insert `ANNSUedaBridge.Koike410PFlatFrame
    a := a.insert `ANNSUedaBridge.Koike410PGenerator
    a := a.insert `ANNSUedaBridge.Koike410PGluing
    a := a.insert `ANNSUedaBridge.Koike410PLine
    a := a.insert `ANNSUedaBridge.Koike410PLocalNorm
    a := a.insert `ANNSUedaBridge.Koike410PMetric
    a := a.insert `ANNSUedaBridge.Koike410PNorm
    a := a.insert `ANNSUedaBridge.Koike410POrder
    a := a.insert `ANNSUedaBridge.Koike410POverlap
    a := a.insert `ANNSUedaBridge.Koike410PParameter
    a := a.insert `ANNSUedaBridge.Koike410PRealComparison
    a := a.insert `ANNSUedaBridge.Koike410PReciprocal
    a := a.insert `ANNSUedaBridge.Koike410PRefinement
    a := a.insert `ANNSUedaBridge.Koike410PSameSurface
    a := a.insert `ANNSUedaBridge.Koike410PSection
    a := a.insert `ANNSUedaBridge.Koike410PSectionOfOrder
    a := a.insert `ANNSUedaBridge.Koike410PSmooth
    a := a.insert `ANNSUedaBridge.Koike410PSmoothRadius
    a := a.insert `ANNSUedaBridge.Koike410PSmoothTheorem
    a := a.insert `ANNSUedaBridge.Koike410PSurface
    a := a.insert `ANNSUedaBridge.Koike410PTransport
    a := a.insert `ANNSUedaBridge.Koike410PTrivialization
    a := a.insert `ANNSUedaBridge.Koike410PUedaRadius
    a := a.insert `ANNSUedaBridge.Koike410PWindows
    a := a.insert `ANNSUedaBridge.LerayCofinal
    a := a.insert `ANNSUedaBridge.LerayNeighborhood
    a := a.insert `ANNSUedaBridge.LiftComparison
    a := a.insert `ANNSUedaBridge.LiftDegree
    a := a.insert `ANNSUedaBridge.LiftDiagram
    a := a.insert `ANNSUedaBridge.LiftKernel
    a := a.insert `ANNSUedaBridge.LiftPolynomial
    a := a.insert `ANNSUedaBridge.LiftPost
    a := a.insert `ANNSUedaBridge.LiftStalks
    a := a.insert `ANNSUedaBridge.PicardCompletionMap
    a := a.insert `ANNSUedaBridge.PicardGermCohomology
    a := a.insert `ANNSUedaBridge.PicardGermCompletion
    a := a.insert `ANNSUedaBridge.PicardGermLine
    a := a.insert `ANNSUedaBridge.PicardNeighborhoodIso
    a := a.insert `ANNSUedaBridge.PicardOpenTrace
    a := a.insert `ANNSUedaBridge.PicardTraceNaturality
    a := a.insert `ANNSUedaBridge.PicardTraceRestriction
    a := a.insert `ANNSUedaBridge.PicardTraceUnits
    a := a.insert `ANNSUedaBridge.PointedModelBijection
    a := a.insert `ANNSUedaBridge.PointedModelComposition
    a := a.insert `ANNSUedaBridge.PointedModelDefinition
    a := a.insert `ANNSUedaBridge.PointedModelEquality
    a := a.insert `ANNSUedaBridge.PointedModelGerm
    a := a.insert `ANNSUedaBridge.PointedModelIdeal
    a := a.insert `ANNSUedaBridge.PointedModelIsomorphism
    a := a.insert `ANNSUedaBridge.PointedModelProposition
    a := a.insert `ANNSUedaBridge.Ueda81Actions
    a := a.insert `ANNSUedaBridge.Ueda81Ambient
    a := a.insert `ANNSUedaBridge.Ueda81ArbitraryLifts
    a := a.insert `ANNSUedaBridge.Ueda81Assembly
    a := a.insert `ANNSUedaBridge.Ueda81AtPoint
    a := a.insert `ANNSUedaBridge.Ueda81AtlasComparison
    a := a.insert `ANNSUedaBridge.Ueda81AtlasFrames
    a := a.insert `ANNSUedaBridge.Ueda81Bundle
    a := a.insert `ANNSUedaBridge.Ueda81Change
    a := a.insert `ANNSUedaBridge.Ueda81Cohomology
    a := a.insert `ANNSUedaBridge.Ueda81Complete
    a := a.insert `ANNSUedaBridge.Ueda81CoordinateLift
    a := a.insert `ANNSUedaBridge.Ueda81Discrepancy
    a := a.insert `ANNSUedaBridge.Ueda81Extension
    a := a.insert `ANNSUedaBridge.Ueda81FirstComparison
    a := a.insert `ANNSUedaBridge.Ueda81FlatCover
    a := a.insert `ANNSUedaBridge.Ueda81Frames
    a := a.insert `ANNSUedaBridge.Ueda81FromImages
    a := a.insert `ANNSUedaBridge.Ueda81Generator
    a := a.insert `ANNSUedaBridge.Ueda81HomCycle
    a := a.insert `ANNSUedaBridge.Ueda81HomIso
    a := a.insert `ANNSUedaBridge.Ueda81HomLocal
    a := a.insert `ANNSUedaBridge.Ueda81HomProduct
    a := a.insert `ANNSUedaBridge.Ueda81HomTheorem
    a := a.insert `ANNSUedaBridge.Ueda81IdealJets
    a := a.insert `ANNSUedaBridge.Ueda81Independence
    a := a.insert `ANNSUedaBridge.Ueda81InternalHom
    a := a.insert `ANNSUedaBridge.Ueda81Isomorphism
    a := a.insert `ANNSUedaBridge.Ueda81Layers
    a := a.insert `ANNSUedaBridge.Ueda81Lift
    a := a.insert `ANNSUedaBridge.Ueda81LiftChart
    a := a.insert `ANNSUedaBridge.Ueda81LiftClass
    a := a.insert `ANNSUedaBridge.Ueda81LiftCoincide
    a := a.insert `ANNSUedaBridge.Ueda81LiftDescent
    a := a.insert `ANNSUedaBridge.Ueda81LiftDifference
    a := a.insert `ANNSUedaBridge.Ueda81LiftEvaluation
    a := a.insert `ANNSUedaBridge.Ueda81LiftRefinement
    a := a.insert `ANNSUedaBridge.Ueda81LiftUnique
    a := a.insert `ANNSUedaBridge.Ueda81LinearCriterion
    a := a.insert `ANNSUedaBridge.Ueda81LinearMaps
    a := a.insert `ANNSUedaBridge.Ueda81LocalLift
    a := a.insert `ANNSUedaBridge.Ueda81LocalMaps
    a := a.insert `ANNSUedaBridge.Ueda81Overlap
    a := a.insert `ANNSUedaBridge.Ueda81Pairing
    a := a.insert `ANNSUedaBridge.Ueda81Proposition
    a := a.insert `ANNSUedaBridge.Ueda81Ratio
    a := a.insert `ANNSUedaBridge.Ueda81Realization
    a := a.insert `ANNSUedaBridge.Ueda81Realize
    a := a.insert `ANNSUedaBridge.Ueda81ReduceExact
    a := a.insert `ANNSUedaBridge.Ueda81ReduceExtension
    a := a.insert `ANNSUedaBridge.Ueda81Restriction
    a := a.insert `ANNSUedaBridge.Ueda81Specified
    a := a.insert `ANNSUedaBridge.Ueda81ToImages
    a := a.insert `ANNSUedaBridge.Ueda81Transport
    a := a.insert `ANNSUedaBridge.Ueda81Trivialization
    return a
  let actual := env.header.moduleNames.filter (fun m => names.contains m)
  unless actual.size == names.size do throwError m!"Some modules missing {actual.size} / {names.size}"
  -- Read the constants in each compiled module. A generated equation theorem
  -- can also occur in an earlier import under the same name.
  let mut goals : Array Name := #[]
  let mut roots : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    if names.contains env.header.moduleNames[i]! then
      for ci in env.header.moduleData[i]!.constants do
        unless roots.contains ci.name do
          roots := roots.insert ci.name
          goals := goals.push ci.name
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
  logInfo m!"RELEASE89_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DeltaAudit
