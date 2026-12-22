import ANNS.ChapterIII.KodairaEmbedding
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.theorem_2_136
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.embedding_of_interpolation
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.kodaira_converse
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.independent_of_basis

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.theorem_2_136
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.kodaira_forward,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.kodaira_converse,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191,`ANNS.ChapterIII.ComplexGeometry.Serre.lemma_2_121_i,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.mini_2_26,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135_monotone] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.embedding_of_interpolation
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Defines.embedding,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Defines.pullbackIso,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Defines.factor,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.prescribe_direction,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.first_square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.kodaira_converse
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Defines.pullbackIso,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.MetricTransfer.positive,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.root_positive,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.powerWeight] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.independent_of_basis
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.evaluation_kernel,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.inBasis_mk,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.eval_zero_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
