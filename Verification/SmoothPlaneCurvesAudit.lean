import ANNS.ChapterIII.SmoothPlaneCurves
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.exercise_3_ii
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.connected
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.degree_locus
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.exercise_3_iii
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Diagonal.fermat_elliptic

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.exercise_3_ii
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.divisor_iso,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.degree_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.canonical_iso,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.canonical_coefficient,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.h_squared] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.connected
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.meet_primes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.positive,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.restrict_disjoint,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.coeff_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.real_zero,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.unique_prime] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.degree_locus
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.branch_degree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.bijective_degree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.single_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.degree_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.exercise_3_iii
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.connected,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.canonical_iso_locus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.adjunction_pic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.canonical_degree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.solve_genus] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Diagonal.fermat_elliptic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Diagonal.fermat_genus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Diagonal.simple,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.grad_squarefree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.independent_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_one_iff_elliptic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
