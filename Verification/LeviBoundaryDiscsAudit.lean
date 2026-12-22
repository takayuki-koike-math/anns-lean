import ANNS.ChapterIII.LeviBoundaryDiscs
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Cartan.Boundary.Supporting.positive_pole
#print axioms ANNS.ChapterIII.Cartan.Boundary.Supporting.negative_discs
#print axioms ANNS.ChapterIII.Cartan.Boundary.Supporting.negative_not_convex
#print axioms ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.Fits.centre_in_hull
#print axioms ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.Fits.maximum
#print axioms ANNS.ChapterIII.Cartan.Boundary.Concavity.NegativeBoundary.constant
#print axioms ANNS.ChapterIII.Cartan.Boundary.Concavity.NegativeBoundary.discs
#print axioms ANNS.ChapterIII.Cartan.Boundary.Side.negative_disc
#print axioms ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.constant
#print axioms ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.interior_peak
#print axioms ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.transfer
#print axioms ANNS.ChapterIII.Cartan.Boundary.Concavity.constants_bijective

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
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Supporting.positive_pole
    [`ANNS.ChapterIII.Cartan.Boundary.Supporting.chart_exists,`ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.support_regular,`ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.support_touch,`ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.pole] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Supporting.negative_discs
    [`ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.cylinder,`ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.Fits.centre_in_hull,`ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.Fits.noncompact] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Supporting.negative_not_convex
    [`ANNS.ChapterIII.Cartan.Boundary.Supporting.negative_discs,`ANNS.ChapterIII.Bumping.Runge.compact_preimage] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.Fits.centre_in_hull
    [`ANNS.ChapterIII.Cartan.Boundary.centre_in_hull] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart.Fits.maximum
    [`Complex.norm_le_of_forall_mem_frontier_norm_le] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Concavity.NegativeBoundary.constant
    [`ANNS.ChapterIII.Cartan.Boundary.Concavity.NegativeBoundary.discs,`ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.constant] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Concavity.NegativeBoundary.discs
    [`ANNS.ChapterIII.Cartan.Boundary.Concavity.chart_side,`ANNS.ChapterIII.Cartan.Boundary.Concavity.eigen_negative,`ANNS.ChapterIII.Cartan.Boundary.Side.negative_disc] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Side.negative_disc
    [`ANNS.ChapterIII.Cartan.Boundary.Side.correct_normal,`ANNS.ChapterIII.Cartan.Boundary.negative_correction,`ANNS.ChapterIII.Cartan.Boundary.tangent_laplacian] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.constant
    [`ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.interior_peak,`ANNS.ChapterIII.Cartan.Boundary.Concavity.peak] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.interior_peak
    [`ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.transfer] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Concavity.DiscBoundary.transfer
    [`Complex.eventually_eq_of_isLocalMax_norm] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Cartan.Boundary.Concavity.constants_bijective
    [`ANNS.ChapterIII.Cartan.Boundary.Concavity.section_eq,`ANNS.ChapterIII.Cartan.Boundary.Concavity.section_constant,`ANNS.ChapterIII.Cartan.Boundary.Concavity.NegativeBoundary.constant] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
