import ANNS.ChapterIII.SimpleNormalCrossings
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.normal_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.effective_monomial
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.monomial_snc
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.Cubic.distinction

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.normal_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.InChart.monomial,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.factorization,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.unit_equation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.chart_of_equation,`dvd_prime_pow,`exists_dvd_and_dvd_of_dvd_mul,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.zeros_ideal] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.effective_monomial
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.normal_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.zero_ofWeil,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.monomial_snc
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.snc_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.component_iff,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.divisor_monomial,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.coordinates_normal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.axis_smooth,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.Cubic.distinction
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.of_inverse,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.of_embedding,`ANNS.ChapterIII.Biholomorphic.local_inverse,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.irreducible,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.singular,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.crossing] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
