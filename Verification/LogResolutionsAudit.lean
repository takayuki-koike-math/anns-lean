import ANNS.ChapterIII.LogResolutions
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.invertible_iff_cartier
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.correspondence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.nonzero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.codimension_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.BlowsUp.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Steps.over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.theorem_2_71
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.formula_168
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.monomial
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.monomial_opens
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.compact_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.compact_resolution
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.unit_resolution
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.zero_excluded
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.principalization_cartier
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.unit_log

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.invertible_iff_cartier
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdealFrame.regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdealFrame.generates,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocallyPrincipal.of_invertible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocallyPrincipal.cartier,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.unique_cartier] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.correspondence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.invertible_iff_cartier] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_coherent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.map_generated] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.nonzero_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.stalk_zero_of_interior,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NonzeroOnComponents.dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.nonzero_of_dense] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.codimension_one
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.BlowsUp.iso_of_invertible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.invertible_hypersurface] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.BlowsUp.unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.BlowsUp] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Steps.over
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stage.over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.blowdown_over] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.theorem_2_71
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput.resolve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalConstruction.resolve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_of_steps,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Steps.over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.formula_168,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.formula_168
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.principalized_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.invertible_iff_cartier,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_support,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.exceptional
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.support,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.away_exceptional,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.monomial
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.monomial_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Principalized.monomial,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.normal_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.monomial_opens
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.monomial_at] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.compact_support
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Near.global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalConstruction.resolve] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.compact_resolution
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput.resolve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Near.global] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.unit_resolution
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.identity_resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.ideal_one,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.zero_excluded
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.zero_not_invertible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.nonzero_stalk] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.principalization_cartier
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput.resolve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.cartier,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.effective_iff_principalized,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.invertible_iff_cartier,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_support] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.unit_log
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.identity_resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.unit_invertible] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
