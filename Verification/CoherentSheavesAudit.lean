import ANNS.ChapterIII.CoherentSheaves
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.remark_1_37
#print axioms ANNS.ChapterIII.example_1_38
#print axioms ANNS.ChapterIII.proposition_1_39
#print axioms ANNS.ChapterIII.lemma_1_40
#print axioms ANNS.ChapterIII.lemma_1_40_coherent
#print axioms ANNS.ChapterIII.theorem_1_41_functions
#print axioms ANNS.ChapterIII.Holomorphic.sections
#print axioms ANNS.ChapterIII.Holomorphic.stalkEquiv
#print axioms ANNS.ChapterIII.lemma_1_42
#print axioms ANNS.ChapterIII.Holomorphic.span_on_product
#print axioms ANNS.ChapterIII.proposition_1_43
#print axioms ANNS.ChapterIII.proposition_1_43_ideal
#print axioms ANNS.ChapterIII.theorem_1_44
#print axioms ANNS.ChapterIII.theorem_1_44_ideal
#print axioms ANNS.ChapterIII.corollary_1_45
#print axioms ANNS.ChapterIII.corollary_1_45_tuple
#print axioms ANNS.ChapterIII.corollary_1_45_zero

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
  checkReferences `ANNS.ChapterIII.remark_1_37
    [`ANNS.ChapterII.SheafModules.epi_iff_surjective_stalkMap] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.example_1_38
    [`ANNS.ChapterII.SheafModules.mono_iff_injective_stalkMap] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.proposition_1_39
    [`Oka.Grauert.kernel_coherent,`Oka.Grauert.coherent_extension,`Oka.Grauert.cokernel_coherent]
    [`Oka.AnalyticSheaf.oka_first,`Oka.AnalyticSheaf.structureSheaf_coherent]
  checkReferences `ANNS.ChapterIII.lemma_1_40
    [`ANNS.ChapterIII.Coherence.coherent_free] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.theorem_1_41_functions
    [`Oka.AnalyticSheaf.oka_first,`ANNS.ChapterIII.Holomorphic.stalkEquiv] []
  checkReferences `ANNS.ChapterIII.lemma_1_42
    [`Oka.relation_mem_span_bounded_polynomial_relations_at]
    [`Oka.AnalyticSheaf.oka_first,`Oka.AnalyticSheaf.structureSheaf_coherent]
  checkReferences `ANNS.ChapterIII.proposition_1_43
    [`ANNS.ChapterIII.theorem_1_41,`ANNS.ChapterIII.Coherence.Coherent.sub] []
  checkReferences `ANNS.ChapterIII.theorem_1_44
    [`Oka.Grauert.Uniformity.stationary,`Oka.Grauert.finite_model_atlas] []
  checkReferences `ANNS.ChapterIII.corollary_1_45
    [`Oka.Grauert.Uniformity.finite_sum,`ANNS.ChapterIII.Strong.generated_eq_sum] []
