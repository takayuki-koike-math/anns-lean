import ANNS.ChapterIII.BallDolbeaultVanishing
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.example_2_117
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.ball_bundle
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.ball_convex
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.in_sublevel
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.closed_sublevel
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.domain_vanishing
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.domain_currents
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.on_domain
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.identify
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.vanishing
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.additiveComparison
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.additiveIso
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.ball_solve
#print axioms ANNS.ChapterIII.ComplexGeometry.Domains.ball_solve_current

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.example_2_117
    [`ANNS.ChapterIII.ComplexGeometry.Domains.ball_bundle] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.ball_bundle
    [`ANNS.ChapterIII.ComplexGeometry.Domains.ball_convex,`ANNS.ChapterIII.ComplexGeometry.Domains.domain_vanishing,`ANNS.ChapterIII.ComplexGeometry.Domains.domain_currents] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.ball_convex
    [`ANNS.ChapterIII.ComplexGeometry.Domains.in_sublevel,`ANNS.ChapterIII.ComplexGeometry.Domains.sublevel_in_ball,`ANNS.ChapterIII.ComplexGeometry.Domains.hull_closed] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.in_sublevel
    [`ANNS.ChapterIII.ComplexGeometry.Domains.probe_bound,`ANNS.ChapterIII.ComplexGeometry.Domains.probe_self] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.closed_sublevel
    [`ANNS.ChapterIII.Plurisubharmonic.Mollifier.norm_bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.domain_vanishing
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.vanishing,`ANNS.ChapterIII.ComplexGeometry.Domains.on_domain,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Object.coherent] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.domain_currents
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toCurrents] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.on_domain
    [`ANNS.ChapterIII.ComplexGeometry.Domains.identify,`ANNS.ChapterIII.Cartan.domain_stein,`Oka.Stein.Thickening.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.identify
    [`ANNS.ChapterIII.ComplexGeometry.Domains.componentEquiv] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.vanishing
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.additiveComparison,`ANNS.ChapterIII.Cartan.vanishing_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.additiveComparison
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.additiveIso,`ANNS.ChapterII.Underlying.compare,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinaryA] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.additiveIso
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.encode_natural] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.ball_solve
    [`ANNS.ChapterIII.ComplexGeometry.Domains.solve,`ANNS.NonnegativeCohomology.primitive_of_subsingleton] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Domains.ball_solve_current
    [`ANNS.ChapterIII.ComplexGeometry.Domains.solve_currents] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
