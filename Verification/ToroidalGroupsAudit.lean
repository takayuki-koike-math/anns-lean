import ANNS.ChapterIII.ToroidalGroups
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Kazama.Toroidal.remark_2_202
#print axioms ANNS.ChapterIII.Kazama.Toroidal.theta_objects
#print axioms ANNS.ChapterIII.Kazama.Toroidal.Multipliers.factor_exists
#print axioms ANNS.ChapterIII.Kazama.Toroidal.theta_iff
#print axioms ANNS.ChapterIII.Kazama.Toroidal.summand_criterion
#print axioms ANNS.ChapterIII.Kazama.Toroidal.theta_H1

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
  checkReferences `ANNS.ChapterIII.Kazama.Toroidal.remark_2_202
    [`ANNS.ChapterIII.Kazama.Toroidal.toroidal,`ANNS.ChapterIII.Kazama.Toroidal.theta_objects,`ANNS.ChapterIII.Kazama.Toroidal.wild_objects,`ANNS.ChapterIII.Kazama.Toroidal.theta_iff,`ANNS.ChapterIII.Kazama.bound_phase_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Toroidal.theta_objects
    [`ANNS.ChapterIII.Kazama.Toroidal.Multipliers.factor_exists,`ANNS.ChapterIII.Kazama.Toroidal.Multipliers.presentation,`ANNS.ChapterIII.Kazama.Toroidal.Multipliers.classify,`ANNS.ChapterIII.Kazama.Toroidal.theta_line_of_presentation] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Toroidal.Multipliers.factor_exists
    [`ANNS.ChapterIII.Kazama.Toroidal.Multipliers.Cycle.frames,`ANNS.ChapterIII.Kazama.Toroidal.units_vanish,`ANNS.ChapterIII.Kazama.Toroidal.affine_hol,`ANNS.ChapterIII.Kazama.Toroidal.affine_int,`ANNS.ChapterIII.Kazama.Toroidal.pic_trivial] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Toroidal.theta_iff
    [`ANNS.ChapterIII.Kazama.Toroidal.theta_of_bound,`ANNS.ChapterIII.Kazama.Toroidal.AllTheta.constant,`ANNS.ChapterIII.Kazama.Toroidal.Summand.factor_iff,`ANNS.ChapterIII.Kazama.Toroidal.quad_diff,`ANNS.ChapterIII.Kazama.Toroidal.solve_three,`ANNS.ChapterIII.Kazama.Toroidal.solve_two] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Toroidal.summand_criterion
    [`ANNS.ChapterIII.Kazama.Toroidal.Summand.primitive,`ANNS.ChapterIII.Kazama.Toroidal.split,`ANNS.ChapterIII.Kazama.Toroidal.vanish,`ANNS.ChapterIII.Kazama.Toroidal.bound_of_solvable,`ANNS.ChapterIII.Kazama.Toroidal.solve_annuli,`ANNS.ChapterIII.Kazama.Toroidal.solvable] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Toroidal.theta_H1
    [`ANNS.ChapterIII.Kazama.Toroidal.remark_2_202,`ANNS.ChapterIII.Kazama.Suspension.sheaf_dichotomy] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
