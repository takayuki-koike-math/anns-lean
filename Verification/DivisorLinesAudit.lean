import ANNS.ChapterIII.DivisorLines
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.rank
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Eqn.ratio
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.canonical_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.proposition_2_65
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.componentwise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.tensor_bundle
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.dual_bundle
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.divide_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.divide_canonical
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.idealIso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.ideal_space
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Multiplicity.double_point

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.rank
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.glue,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.bijective_expand,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.coord_cut,`ANNS.ChapterII.Ringed.RankDescent.Frames.rank] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Eqn.ratio
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.coord_mul,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Eqn.basis,`ANNS.ChapterII.Ringed.RankDescent.Triv.lineFrame] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.canonical_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.allows_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.effective_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.proposition_2_65
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.geometric_sections,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.zero_ofWeil,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.zero_weil,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.zero_cartier,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.toWeil_family,`ANNS.ChapterII.Ringed.FramePullback.frames,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Gluing.recover,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.componentwise
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.connected,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.inequality,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.allows_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.zero_or_unit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.restrict_pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.effective_compare,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.tensor_bundle
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.pic_mul,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.change_mul,`ANNS.ChapterII.Ringed.Descent.remark_3_104,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.tensor_class] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.dual_bundle
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.pic_inv,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.dual_class] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.divide_value
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.sectionIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Gluing.recover_read] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.divide_canonical
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.canonical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.divide] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.idealIso
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.negative_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.negative_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.in_ideal] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.ideal_space
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.ideal_stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.ideal_finite,`ANNS.ChapterIII.ComplexGeometry.proposition_2_36_ii] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Multiplicity.double_point
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Multiplicity.recovers,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Multiplicity.weil,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisor_pow,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.strict,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
