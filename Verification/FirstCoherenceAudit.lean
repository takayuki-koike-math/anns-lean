import ANNS.ChapterIII.OkaFirst
import ANNS.ChapterIII.StalkGenerators
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.definition_1_36
#print axioms ANNS.ChapterIII.Coherence.relationStalkIso
#print axioms ANNS.ChapterIII.Coherence.relationCoordinates_germ
#print axioms ANNS.ChapterIII.Coherence.relations_iff_uniform
#print axioms ANNS.ChapterIII.Coherence.relations_iff_coordinates
#print axioms Oka.AnalyticSheaf.oka_first
#print axioms ANNS.ChapterIII.theorem_1_41
#print axioms ANNS.ChapterIII.theorem_1_41_zero
#print axioms ANNS.ChapterIII.theorem_1_41_relations

#print axioms ANNS.ChapterIII.theorem_1_41_stalk_relations
#print axioms ANNS.ChapterIII.theorem_1_41_uniform

/-- Check both the origin of Oka I and the use of the ANNS kernel theorem. -/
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
  checkReferences `ANNS.ChapterIII.definition_1_36
    [`ANNS.ChapterII.SheafModules.germ_hom_smul,`Oka.AnalyticSheaf.Coherent,
     `ANNS.ChapterIII.Coherence.Slice.locallyFinitelyGenerated_iff]
    [`Oka.AnalyticSheaf.oka_first,`Oka.AnalyticSheaf.structureSheaf_coherent,
     `Oka.SiteSections.kernel_isFiniteType]
  checkReferences `ANNS.ChapterIII.Coherence.relationStalkIso
    [`ANNS.ChapterII.SheafModules.kernelStalkIso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.theorem_1_41
    [`Oka.AnalyticSheaf.oka_first,`ANNS.ChapterIII.Coherence.coherent_iff_oka,
     `ANNS.ChapterII.SheafModules.stalkObj] []
  checkReferences `ANNS.ChapterIII.Coherence.relations_iff_coordinates
    [`ANNS.ChapterII.SheafModules.kernelStalkIso,`ANNS.ChapterIII.Coherence.freeStalk]
    [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.theorem_1_41_stalk_relations
    [`Oka.AnalyticSheaf.oka_first,`ANNS.ChapterII.SheafModules.kernelStalkIso,
      `ANNS.ChapterIII.Coherence.relationCoordinates_germ] []
