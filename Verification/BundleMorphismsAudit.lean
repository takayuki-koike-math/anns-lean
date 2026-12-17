import ANNS.ChapterIII.BundleMorphisms
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.remark_2_13
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.no_kernel_trivialization
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.kernel_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.image_not_subbundle
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.representative
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.counterexample
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.map_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.holomorphic
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.over_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.trivial_iff_frame
#print axioms ANNS.ChapterIII.ComplexGeometry.coherent_sequence
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Object.maps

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.remark_2_13
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.a_restricted,`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.b_restricted,`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.not_restricted,`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.composition] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.no_kernel_trivialization
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.no_continuous_kernel_section] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.kernel_zero
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.mono] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.image_not_subbundle
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.fiber_kernel_nonzero,`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.not_mono] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.representative
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.stalk_origin,`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.at_origin,`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.divisible_iff] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.counterexample
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.not_free,`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.not_locally_free,`Oka.Grauert.Locality.coherent_of_cover,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.map_iff
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.good_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.operator_good] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.holomorphic
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.iso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.overEquiv,`ANNS.ChapterII.Ringed.GeometricDescent.Operators.iso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.over_comp
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.HomBundle.over_apply] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.trivial_iff_frame
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.trivial_iff_free,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Frame.free] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.coherent_sequence
    [`ANNS.ChapterIII.ComplexGeometry.corollary_2_16,`ANNS.ChapterIII.ComplexGeometry.corollary_2_5_coherent,`Oka.Grauert.Locality.coherent_of_cover,`ANNS.ChapterIII.Coherence.Coherent.image] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Object.maps
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.coherent,`Oka.AnalyticSheaf.oka_first] []
