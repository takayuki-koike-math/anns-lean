import ANNS.ChapterIII.DivisorsAndEquations
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.definition_2_59
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.on_pure_space
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.analytic_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.support_restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.restrict_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.proposition_2_60
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.overlap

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.definition_2_59
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.Admissible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.IsPrimeDivisor] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.on_pure_space
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.pure,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.closed_add,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.analytic_support
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.support_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.finite_union] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.support_restrict
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.over_cover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.over_unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.identity,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.exclusive,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.open_prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.admissible_restriction,`Oka.Stein.IsStein.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.locally_finite] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.restrict_comp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.over_comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.member,`Oka.Stein.IsStein.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.locally_finite] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.proposition_2_60
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.product_ideal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.prime_equation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.component_dim,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.trace_component,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.branch_realized,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.mem_all,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.reduced_product,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.neighborhood,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.Regular.quotient,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163,`ANNS.ChapterIII.ComplexGeometry.corollary_2_5,`ANNS.ChapterI.theorem_5_19,`Finset.prod_dvd_of_isRelPrime,`TopCat.Sheaf.existsUnique_gluing] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.overlap
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.Generates.associated,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.Regular.quotient] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
