import ANNS.ChapterIII.QConvexSpaces
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.QConvexity.pass_iff
#print axioms ANNS.ChapterIII.QConvexity.at_iff_patch
#print axioms ANNS.ChapterIII.QConvexity.manifold_iff
#print axioms ANNS.ChapterIII.QConvexity.weak_iff
#print axioms ANNS.ChapterIII.QConvexity.flatten
#print axioms ANNS.ChapterIII.QConvexity.compact_weak
#print axioms ANNS.ChapterIII.QConvexity.strong_ball_q
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.strong_ball
#print axioms ANNS.ChapterIII.QConvexity.compact_positive
#print axioms ANNS.ChapterIII.QConvexity.isolated_max
#print axioms ANNS.ChapterIII.QConvexity.Restriction.closed_complete
#print axioms ANNS.ChapterIII.QConvexity.Restriction.ideal_convex
#print axioms ANNS.ChapterIII.QConvexity.lemma_2_153
#print axioms ANNS.ChapterIII.QConvexity.RealModel.strong_n
#print axioms ANNS.ChapterIII.QConvexity.RealModel.critical_exhaustion
#print axioms ANNS.ChapterIII.QConvexity.Direction.Critical.completion

private def checkReferences (src : Name) (needed avoided : List Name) : CommandElabM Unit := do
  let kernel := (← getEnv).toKernelEnv
  let mut pending := #[src]
  let mut seen : Std.HashSet Name := {}
  let mut i := 0
  while i < pending.size do
    let k := pending[i]!
    i := i+1
    if seen.contains k then continue
    seen := seen.insert k
    let some v := kernel.find? k | throwError "unknown declaration {k}"
    if let .axiomInfo _ := v then
      unless [`propext,`Classical.choice,`Quot.sound].contains k do
        throwError "unexpected axiom {k} in {src}"
    for n in v.type.getUsedConstants do
      if !seen.contains n then pending := pending.push n
    let more := match v with
      | .defnInfo a => a.value.getUsedConstants
      | .thmInfo a => a.value.getUsedConstants
      | .opaqueInfo a => a.value.getUsedConstants
      | .inductInfo a => a.ctors.toArray
      | _ => #[]
    for n in more do
      if !seen.contains n then pending := pending.push n
  for n in needed do
    unless seen.contains n do throwError "{src} does not use {n}"
  for n in avoided do
    if seen.contains n then throwError "{src} depends on {n}"
  logInfo m!"SOURCE_OK {src} reachable={seen.size} required={needed} excluded={avoided}"

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.QConvexity.pass_iff
    [`ANNS.ChapterIII.QConvexity.plane_iff,`ANNS.ChapterIII.QConvexity.OnPlane.bound,`ANNS.ChapterIII.QConvexity.exists_plane] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.at_iff_patch
    [`ANNS.ChapterIII.QConvexity.Test.correct] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.manifold_iff
    [`ANNS.ChapterIII.QConvexity.atlas_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.same_manifold] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.weak_iff
    [`ANNS.ChapterIII.QConvexity.flatten,`ANNS.ChapterIII.QConvexity.QComplete.convex] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.flatten
    [`ANNS.ChapterIII.QConvexity.flatten_at,`ANNS.ChapterIII.QConvexity.post_exhausts] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.compact_weak
    [`ANNS.ChapterIII.QConvexity.constant_at] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.strong_ball_q
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.strong_ball,`ANNS.ChapterIII.QConvexity.strong_one_complete] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.strong_ball
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.log_compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.log_smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.log_strict,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.open_exhausts] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.compact_positive
    [`ANNS.ChapterIII.QConvexity.compact_iff_dim,`ANNS.ChapterIII.QConvexity.compact_finite,`ANNS.ChapterIII.QConvexity.isolated_max,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.compact_peak] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.isolated_max
    [`ANNS.ChapterIII.Plurisubharmonic.Space.PshAt.local_maximum,`ANNS.ChapterIII.Plurisubharmonic.Strict.StrictAt.perturb,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.distance_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.Restriction.closed_complete
    [`ANNS.ChapterIII.QConvexity.Restriction.restrict_on,`ANNS.ChapterIII.QConvexity.Restriction.proper_exhaustion] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.Restriction.ideal_convex
    [`ANNS.ChapterIII.QConvexity.Restriction.closed_convex,`ANNS.ChapterIII.QConvexity.Restriction.restrict_at] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.lemma_2_153
    [`ANNS.ChapterIII.QConvexity.metric_input,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.ofExhaustion_complete,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.ofExhaustion_kahler] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.RealModel.strong_n
    [`ANNS.ChapterIII.QConvexity.RealModel.critical_exhaustion,`ANNS.ChapterIII.QConvexity.Direction.Critical.completion] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.RealModel.critical_exhaustion
    [`ANNS.ChapterIII.QConvexity.RealModel.hermitian,`ANNS.ChapterIII.QConvexity.RealModel.strict_radius,`ANNS.ChapterIII.QConvexity.RealModel.pair_in_frame,`ANNS.GreeneWu.scalar_embedding] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.Direction.Critical.completion
    [`ANNS.ChapterIII.QConvexity.Direction.Critical.sequence,`ANNS.ChapterIII.QConvexity.Growth.smooth,`ANNS.ChapterIII.QConvexity.Growth.unbounded] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
