import ANNS.ChapterIII.LocalAlgebra
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Weierstrass.regular_iff
#print axioms ANNS.ChapterIII.Weierstrass.distinguished_iff
#print axioms ANNS.ChapterIII.Weierstrass.theorem_1_28
#print axioms ANNS.ChapterIII.Weierstrass.theorem_1_29
#print axioms ANNS.ChapterIII.Weierstrass.lemma_1_30
#print axioms ANNS.ChapterIII.Weierstrass.lemma_1_30_family
#print axioms ANNS.ChapterIII.Weierstrass.proposition_1_31_algebra
#print axioms ANNS.ChapterIII.Weierstrass.proposition_1_31_module
#print axioms ANNS.ChapterIII.Weierstrass.proposition_1_31_module_symm
#print axioms ANNS.ChapterIII.Weierstrass.powerBasis_apply
#print axioms ANNS.ChapterIII.Weierstrass.maximal_eq_coordinates
#print axioms ANNS.ChapterIII.Weierstrass.residueEquiv
#print axioms ANNS.ChapterIII.theorem_1_32
#print axioms ANNS.ChapterIII.theorem_1_33
#print axioms ANNS.ChapterIII.theorem_1_33_factors
#print axioms ANNS.ChapterIII.theorem_1_33_unique
#print axioms ANNS.ChapterIII.remark_1_34
#print axioms ANNS.ChapterIII.Weierstrass.remark_1_34_double_point
#print axioms ANNS.ChapterIII.Weierstrass.double_point_not_domain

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
  checkReferences `ANNS.ChapterIII.Weierstrass.theorem_1_29
    [`Oka.HolGerm.prepared_polynomial_factor,`ANNS.ChapterIII.Weierstrass.preparation_unique] [`ANNS.ChapterIII.Weierstrass.theorem_1_28,`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Weierstrass.theorem_1_28
    [`Oka.HolGerm.distinguished_division,`ANNS.ChapterIII.Weierstrass.theorem_1_29,`ANNS.ChapterIII.Weierstrass.division_unique] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Weierstrass.proposition_1_31_module
    [`Oka.HolGerm.distinguished_remainder_zero,`ANNS.ChapterIII.Weierstrass.remainder_exists] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.theorem_1_32
    [`Oka.HolGerm.noetherian,`ANNS.ChapterIII.Holomorphic.stalkEquiv] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.theorem_1_33
    [`ANNS.ChapterIII.Holomorphic.stalkEquiv,`ANNS.ChapterIII.Weierstrass.theorem_1_33,`ANNS.ChapterIII.Weierstrass.lemma_1_30,`ANNS.ChapterIII.Weierstrass.theorem_1_29,`ANNS.ChapterIII.Weierstrass.proposition_1_31_algebra,`Oka.HolGerm.noetherian] [`Oka.AnalyticSheaf.oka_first]
