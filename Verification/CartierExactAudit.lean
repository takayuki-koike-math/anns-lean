import ANNS.ChapterIII.CartierExact
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.stalkEquivSpace
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.quotientStalk
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.shortExact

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.stalkEquivSpace
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.regular_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.value_surjective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.extends_coherent,`ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.local_relations,`ANNS.ChapterIII.Coherence.finite_germ_equalities] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.quotientStalk
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.atStalk_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.near_equal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.unit_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.extends_units,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.extends_coherent] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.shortExact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.kernel,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.principal_hol,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.holUnits_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.project_epi,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.section_equation,`ANNS.ChapterII.Transition.exact_of_sections,`TopCat.Sheaf.isLocallySurjective_iff_epi] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
