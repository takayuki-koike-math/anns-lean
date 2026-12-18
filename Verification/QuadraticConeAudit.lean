import ANNS.ChapterIII.QuadraticCone
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.QuadraticCone.singular_codim
#print axioms ANNS.ChapterIII.ComplexGeometry.QuadraticCone.not_cartier
#print axioms ANNS.ChapterIII.ComplexGeometry.QuadraticCone.SmoothPart.comparison
#print axioms ANNS.ChapterIII.ComplexGeometry.QuadraticCone.index_two
#print axioms ANNS.ChapterIII.ComplexGeometry.QuadraticCone.example_2_68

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.QuadraticCone.singular_codim
    [`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.Sheet.smooth_off,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.x_irreducible,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.not_prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.point_ideal] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.QuadraticCone.not_cartier
    [`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.no_odd_unit,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.forced_axis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Puncture.compare_sections,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.Full.evaluate,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.coprime_near_coherent,`ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.local_relations] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.QuadraticCone.SmoothPart.comparison
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.restrict_single_of_squarefree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.toWeil_family,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.z_prime,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.Sheet.stalkEquiv,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.QuadraticCone.index_two
    [`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.even_iff,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.SmoothPart.equality_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.onOpen_iff,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.QuadraticCone.example_2_68
    [`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.index_two,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.smooth_line,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.irreducible_line,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.singular_codim,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.doubled,`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.div_x,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
